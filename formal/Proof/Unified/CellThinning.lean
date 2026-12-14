module

public import Proof.Unified.MonoPois
public import Proof.SmallBudget.Contact.NearWitness
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! Exact Poisson cell thinning (`cellProb`, `cellExpect`, `poisIID_cell_decomp`) and closed-form
exponential/linear lower bounds on `bellmanDelta` (`bellmanDelta_ge_exp`, `bellmanDelta_ge_linear`). -/

open ENNReal NNReal

namespace leanSphincs.Security.Unified

open Concrete ForsPrice ForsPotential PotentialA EncodingCode HiddenDebt
  leanSphincs.Base.Domination leanSphincs.Base.H0
  leanSphincs.Security.H0Avg leanSphincs.Security.H0

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

/-! ### Section 1: Exact Poisson Cell Thinning (`Cell`, `cellProb`, `cellExpect`, `poisIID_cell_decomp`) -/

section CellDecomp

variable [Params]

abbrev Idx := Fin (2 ^ subtreeHeight)

/-- A big-count cell `(n4?, n5, n6, n7, n8)`. When `n4? = none`, counts `{0..4}` are pooled (`smCut = 5`);
when `n4? = some k4`, exact `k4` indices have count `4` and `{0..3}` are pooled (`smCut = 4`). -/
abbrev Cell := Option ℕ × ℕ × ℕ × ℕ × ℕ

def n4Of (c : Cell) : ℕ := c.1.getD 0

def smCut (c : Cell) : ℕ := if c.1.isSome then 4 else 5

theorem smCut_pos (c : Cell) : 0 < smCut c := by unfold smCut; split_ifs <;> norm_num

def cellSum (c : Cell) : ℕ := n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2

/-- Total Poisson weight of small counts `{0, ..., K - 1}`. -/
noncomputable def pSmK (μ : ℝ≥0) (K : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range K, poisW μ n

/-- Conditional Poisson weight of `n < K` given `n < K`. -/
noncomputable def pCondK (μ : ℝ≥0) (K n : ℕ) : ℝ≥0∞ :=
  poisW μ n / pSmK μ K

theorem pSmK_pos (μ : ℝ≥0) {K : ℕ} (hK : 0 < K) : 0 < pSmK μ K := by
  unfold pSmK
  have h0 : poisW μ 0 ≤ ∑ n ∈ Finset.range K, poisW μ n :=
    Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.2 hK)
  refine lt_of_lt_of_le ?_ h0
  unfold poisW; simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos _)

theorem pSmK_le_one (μ : ℝ≥0) (K : ℕ) : pSmK μ K ≤ 1 := by
  unfold pSmK
  calc ∑ n ∈ Finset.range K, poisW μ n ≤ ∑' n, poisW μ n := sum_le_tsum _
    _ = 1 := poisW_tsum μ

theorem pSmK_ne_top (μ : ℝ≥0) (K : ℕ) : pSmK μ K ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pSmK_le_one μ K)

theorem sum_pCondK (μ : ℝ≥0) {K : ℕ} (hK : 0 < K) : ∑ n ∈ Finset.range K, pCondK μ K n = 1 := by
  unfold pCondK
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact ENNReal.mul_inv_cancel (pSmK_pos μ hK).ne' (pSmK_ne_top μ K)

/-- Number of ordered disjoint 5-tuples of subsets of `Fin M` of sizes `(n4Of c, n5, n6, n7, n8)`. -/
def cellCount (M : ℕ) (c : Cell) : ℕ :=
  let n4 := n4Of c
  M.choose n4 * (M - n4).choose c.2.1 * (M - n4 - c.2.1).choose c.2.2.1 *
    (M - n4 - c.2.1 - c.2.2.1).choose c.2.2.2.1 *
    (M - n4 - c.2.1 - c.2.2.1 - c.2.2.2.1).choose c.2.2.2.2

/-- Exact probability of cell `c` under `Pois(μ)^{⊗ 2^b}`. -/
noncomputable def cellProb (μ : ℝ≥0) (c : Cell) : ℝ≥0∞ :=
  (cellCount (2 ^ subtreeHeight) c : ℝ≥0∞) *
    poisW μ 4 ^ n4Of c * poisW μ 5 ^ c.2.1 * poisW μ 6 ^ c.2.2.1 *
    poisW μ 7 ^ c.2.2.2.1 * poisW μ 8 ^ c.2.2.2.2 *
    pSmK μ (smCut c) ^ (2 ^ subtreeHeight - cellSum c)

/-- Predicate that count vector `k` belongs to cell `c`. -/
def isCell (c : Cell) (k : Idx → ℕ) : Prop :=
  (match c.1 with | none => True | some k4 => (Finset.univ.filter fun l => k l = 4).card = k4) ∧
  (Finset.univ.filter fun l => k l = 5).card = c.2.1 ∧
  (Finset.univ.filter fun l => k l = 6).card = c.2.2.1 ∧
  (Finset.univ.filter fun l => k l = 7).card = c.2.2.2.1 ∧
  (Finset.univ.filter fun l => k l = 8).card = c.2.2.2.2 ∧
  ∀ l, k l ≤ 8

/-- Fixed-count per-index expectation over a list of `(index, count)` pairs. -/
noncomputable def avgListFixed (f : Multiset View → ℝ≥0∞) :
    List (Idx × ℕ) → Multiset View → ℝ≥0∞
  | [], d => f d
  | (l, n) :: rest, d => avgN (fun Xs => avgListFixed f rest (d + Xs.map (l, ·))) n 0

/-- Conditional small-count (`n < K`) i.i.d. expectation over a list of indices. -/
noncomputable def avgListSmK (μ : ℝ≥0) (K : ℕ) (f : Multiset View → ℝ≥0∞) :
    List Idx → Multiset View → ℝ≥0∞
  | [], d => f d
  | l :: rest, d =>
      ∑ n ∈ Finset.range K, pCondK μ K n * avgN (fun Xs => avgListSmK μ K f rest (d + Xs.map (l, ·))) n 0

theorem avgN_shift_add {U : Type} [Fintype U] [Nonempty U] (φ : Multiset U → ℝ≥0∞) (Y : Multiset U) :
    ∀ n X, avgN (fun Z => φ (Y + Z)) n X = avgN φ n (Y + X)
  | 0, _ => rfl
  | n + 1, X => by
      simp only [avgN]
      congr 1; funext u
      rw [avgN_shift_add φ Y n, add_assoc]

theorem avgN_eq_avgL_replicate (f : Multiset View → ℝ≥0∞) (l : Idx) :
    ∀ (n : ℕ) (d : Multiset View),
      avgN (fun Xs => f (d + Xs.map (l, ·))) n 0 = avgL f (List.replicate n l) d
  | 0, d => by simp [avgN, avgL]
  | n + 1, d => by
      simp only [avgN, List.replicate_succ, avgL]
      congr 1; funext m
      have h1 : ∀ Xs : Multiset (FTree → FLeaf),
          d + ({m} + Xs).map (l, ·) = (d + {(l, m)}) + Xs.map (l, ·) := fun Xs => by
        rw [Multiset.map_add, Multiset.map_singleton, add_assoc]
      calc avgN (fun Xs => f (d + Xs.map (l, ·))) n (0 + {m})
          = avgN (fun Xs => f (d + Xs.map (l, ·))) n ({m} + 0) := by rw [zero_add, add_zero]
        _ = avgN (fun Xs => f (d + ({m} + Xs).map (l, ·))) n 0 :=
              (avgN_shift_add (fun Xs => f (d + Xs.map (l, ·))) {m} n 0).symm
        _ = avgN (fun Xs => f ((d + {(l, m)}) + Xs.map (l, ·))) n 0 := by
              congr 1; funext Xs; rw [h1]
        _ = avgL f (List.replicate n l) (d + {(l, m)}) := avgN_eq_avgL_replicate f l n (d + {(l, m)})

theorem avgListFixed_eq_avgL (f : Multiset View → ℝ≥0∞) :
    ∀ (pairs : List (Idx × ℕ)) (d : Multiset View),
      avgListFixed f pairs d = avgL f (pairs.flatMap fun p => List.replicate p.2 p.1) d
  | [], d => rfl
  | (l, n) :: rest, d => by
      simp only [avgListFixed, List.flatMap_cons]
      have hih : (fun Xs : Multiset (FTree → FLeaf) => avgListFixed f rest (d + Xs.map (l, ·))) =
          fun Xs => avgL f (rest.flatMap fun p => List.replicate p.2 p.1) (d + Xs.map (l, ·)) :=
        funext fun Xs => avgListFixed_eq_avgL f rest _
      rw [hih, avgN_eq_avgL_replicate]
      have hgen : ∀ (A B : List Idx) (d0 : Multiset View),
          avgL (fun e => avgL f B e) A d0 = avgL f (A ++ B) d0 := by
        intro A B
        induction A with
        | nil => intro _; rfl
        | cons a A ihA => intro d0; simp only [List.cons_append, avgL]; congr 1; funext m; exact ihA _
      exact hgen (List.replicate n l) _ d

theorem avgListFixed_mono {f g : Multiset View → ℝ≥0∞} (h : ∀ d, f d ≤ g d) :
    ∀ pairs d, avgListFixed f pairs d ≤ avgListFixed g pairs d
  | [], d => h d
  | (_, n) :: rest, _d => avgN_mono (fun _ => avgListFixed_mono h rest _) n 0

theorem avgListSmK_mono (μ : ℝ≥0) (K : ℕ) {f g : Multiset View → ℝ≥0∞} (h : ∀ d, f d ≤ g d) :
    ∀ ls d, avgListSmK μ K f ls d ≤ avgListSmK μ K g ls d
  | [], d => h d
  | _ :: rest, _d => Finset.sum_le_sum fun n _ => mul_le_mul_right (avgN_mono (fun _ => avgListSmK_mono μ K h rest _) n 0) _

theorem avgListFixed_add (f g : Multiset View → ℝ≥0∞) :
    ∀ pairs d, avgListFixed (fun e => f e + g e) pairs d = avgListFixed f pairs d + avgListFixed g pairs d
  | [], _ => rfl
  | (_, n) :: rest, d => by
      simp only [avgListFixed, avgListFixed_add f g rest]
      exact avgN_add _ _ n 0

theorem avgListSmK_add (μ : ℝ≥0) (K : ℕ) (f g : Multiset View → ℝ≥0∞) :
    ∀ ls d, avgListSmK μ K (fun e => f e + g e) ls d = avgListSmK μ K f ls d + avgListSmK μ K g ls d
  | [], _ => rfl
  | _ :: rest, d => by
      simp only [avgListSmK, avgListSmK_add μ K f g rest, avgN_add, mul_add, Finset.sum_add_distrib]

theorem avgListFixed_const_mul (c : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) :
    ∀ pairs d, avgListFixed (fun e => c * f e) pairs d = c * avgListFixed f pairs d
  | [], _ => rfl
  | (_, n) :: rest, d => by
      simp only [avgListFixed, avgListFixed_const_mul c f rest, avgN_const_mul]

theorem avgListSmK_const_mul (μ : ℝ≥0) (K : ℕ) (c : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) :
    ∀ ls d, avgListSmK μ K (fun e => c * f e) ls d = c * avgListSmK μ K f ls d
  | [], _ => rfl
  | _ :: rest, d => by
      simp only [avgListSmK, avgListSmK_const_mul μ K c f rest, avgN_const_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

theorem avgListFixed_const (c : ℝ≥0∞) :
    ∀ pairs d, avgListFixed (fun _ => c) pairs d = c
  | [], _ => rfl
  | (_, n) :: rest, d => by simp only [avgListFixed, avgListFixed_const c rest, avgN_const]

theorem avgListSmK_const (μ : ℝ≥0) {K : ℕ} (hK : 0 < K) (c : ℝ≥0∞) :
    ∀ ls d, avgListSmK μ K (fun _ => c) ls d = c
  | [], _ => rfl
  | _ :: rest, d => by
      simp only [avgListSmK, avgListSmK_const μ hK c rest, avgN_const, ← Finset.sum_mul, sum_pCondK μ hK, one_mul]

/-- Canonical list of all `2^b` indices. -/
noncomputable def allIdx : List Idx := (Finset.univ : Finset Idx).toList

theorem allIdx_nodup : allIdx.Nodup := Finset.nodup_toList _

theorem allIdx_length : allIdx.length = 2 ^ subtreeHeight := by
  unfold allIdx; rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]

/-- Canonical fixed-count pairs `(L4, 4) ++ (L5, 5) ++ (L6, 6) ++ (L7, 7) ++ (L8, 8)` for cell `c`. -/
noncomputable def cellFixedPairs (c : Cell) : List (Idx × ℕ) :=
  let n4 := n4Of c
  (allIdx.take n4).map (·, 4) ++
  ((allIdx.drop n4).take c.2.1).map (·, 5) ++
  ((allIdx.drop (n4 + c.2.1)).take c.2.2.1).map (·, 6) ++
  ((allIdx.drop (n4 + c.2.1 + c.2.2.1)).take c.2.2.2.1).map (·, 7) ++
  ((allIdx.drop (n4 + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2).map (·, 8)

/-- Canonical small-count indices `allIdx.drop (cellSum c)` for cell `c`. -/
noncomputable def cellSmIdxs (c : Cell) : List Idx :=
  allIdx.drop (cellSum c)

/-- Exact conditional expectation of `f` on cell `c` under `Pois(μ)^{⊗ 2^b}`. -/
noncomputable def cellExpect (μ : ℝ≥0) (c : Cell) (f : Multiset View → ℝ≥0∞) : ℝ≥0∞ :=
  avgListFixed (fun d => avgListSmK μ (smCut c) f (cellSmIdxs c) d) (cellFixedPairs c) 0

theorem cellExpect_mono (μ : ℝ≥0) (c : Cell) {f g : Multiset View → ℝ≥0∞} (h : ∀ d, f d ≤ g d) :
    cellExpect μ c f ≤ cellExpect μ c g :=
  avgListFixed_mono (fun d => avgListSmK_mono μ (smCut c) h _ d) _ 0

theorem cellExpect_add (μ : ℝ≥0) (c : Cell) (f g : Multiset View → ℝ≥0∞) :
    cellExpect μ c (fun d => f d + g d) = cellExpect μ c f + cellExpect μ c g := by
  unfold cellExpect
  have h : (fun d => avgListSmK μ (smCut c) (fun e => f e + g e) (cellSmIdxs c) d) =
      fun d => avgListSmK μ (smCut c) f (cellSmIdxs c) d + avgListSmK μ (smCut c) g (cellSmIdxs c) d :=
    funext fun d => avgListSmK_add μ (smCut c) f g _ d
  rw [h, avgListFixed_add]

theorem cellExpect_const_mul (μ : ℝ≥0) (c : Cell) (a : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) :
    cellExpect μ c (fun d => a * f d) = a * cellExpect μ c f := by
  unfold cellExpect
  have h : (fun d => avgListSmK μ (smCut c) (fun e => a * f e) (cellSmIdxs c) d) =
      fun d => a * avgListSmK μ (smCut c) f (cellSmIdxs c) d :=
    funext fun d => avgListSmK_const_mul μ (smCut c) a f _ d
  rw [h, avgListFixed_const_mul]

theorem cellExpect_const (μ : ℝ≥0) (c : Cell) (a : ℝ≥0∞) :
    cellExpect μ c (fun _ => a) = a := by
  unfold cellExpect
  have h : (fun d => avgListSmK μ (smCut c) (fun _ => a) (cellSmIdxs c) d) = fun _ => a :=
    funext fun d => avgListSmK_const μ (smCut_pos c) a _ d
  rw [h, avgListFixed_const]

/-- Conditional small-index (`n < K`) mean of a single-index function `φ`. -/
noncomputable def smAvgK (μ : ℝ≥0) (K : ℕ) (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n 0

theorem marksAt_add_map_eq (l l0 : Idx) (d : Multiset View) (Xs : Multiset (FTree → FLeaf)) :
    marksAt l (d + Xs.map (l0, ·)) = marksAt l d + if l0 = l then Xs else 0 := by
  unfold marksAt
  rw [Multiset.filter_add, Multiset.map_add]
  congr 1
  by_cases h : l0 = l
  · subst h; rw [ite_eq_left rfl]
    have hf : (Xs.map (fun x => (l0, x))).filter (fun v : View => v.1 = l0) = Xs.map (fun x => (l0, x)) := by
      rw [Multiset.filter_eq_self]; intro v hv
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hv; rfl
    rw [hf, Multiset.map_map]; simp [Function.comp]
  · rw [ite_eq_right h]
    have hf : (Xs.map (fun x => (l0, x))).filter (fun v : View => v.1 = l) = 0 := by
      rw [Multiset.filter_eq_nil]; intro v hv
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hv; exact h
    rw [hf, Multiset.map_zero]

theorem avgListSmK_prod_marks (μ : ℝ≥0) (K : ℕ) (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    ∀ (ls : List Idx), ls.Nodup → ∀ (d : Multiset View),
      avgListSmK μ K (fun e => ∏ l ∈ ls.toFinset, φ (marksAt l e)) ls d =
        ∏ l ∈ ls.toFinset, ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n (marksAt l d)
  | [], _, _ => by simp [avgListSmK]
  | l :: ls, hnd, d => by
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
      have hnotF : l ∉ ls.toFinset := by simpa using hnot
      simp only [avgListSmK, List.toFinset_cons]
      have hpt : ∀ (Xs : Multiset (FTree → FLeaf)),
          avgListSmK μ K (fun e => ∏ j ∈ insert l ls.toFinset, φ (marksAt j e)) ls (d + Xs.map (l, ·)) =
          φ (marksAt l d + Xs) * ∏ j ∈ ls.toFinset, ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n (marksAt j d) := fun Xs => by
        have hl_inv : ∀ (t : List Idx), l ∉ t → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
            avgListSmK μ K (fun e => φ (marksAt l e) * g e) t d0 =
              φ (marksAt l d0) * avgListSmK μ K g t d0 := by
          intro t
          induction t with
          | nil => intro _ _ _; rfl
          | cons b t' iht =>
              intro hnt g d0
              have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
              have hnt' : l ∉ t' := fun hm => hnt (List.mem_cons_of_mem b hm)
              simp only [avgListSmK]
              have hstep : ∀ n : ℕ,
                  avgN (fun Ys => avgListSmK μ K (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) n 0 =
                  φ (marksAt l d0) * avgN (fun Ys => avgListSmK μ K g t' (d0 + Ys.map (b, ·))) n 0 := fun n => by
                have hfun : (fun Ys : Multiset (FTree → FLeaf) =>
                      avgListSmK μ K (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) =
                    fun Ys => φ (marksAt l d0) * avgListSmK μ K g t' (d0 + Ys.map (b, ·)) := funext fun Ys => by
                  rw [iht hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
                rw [hfun, avgN_const_mul]
              simp_rw [hstep]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hrew : (fun e : Multiset View => ∏ j ∈ insert l ls.toFinset, φ (marksAt j e)) =
            fun e => φ (marksAt l e) * ∏ j ∈ ls.toFinset, φ (marksAt j e) :=
          funext fun e => Finset.prod_insert hnotF
        rw [hrew, hl_inv ls hnot, marksAt_add_map_eq, ite_eq_left rfl, avgListSmK_prod_marks μ K φ ls hnd']
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : l ≠ j := fun heq => hnotF (heq ▸ hj)
        rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
      simp_rw [hpt]
      have hmul : ∀ n : ℕ,
          avgN (fun Xs => φ (marksAt l d + Xs) *
            ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt j d)) n 0 =
          avgN φ n (marksAt l d) *
            ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt j d) := fun n => by
        rw [show (fun Xs => φ (marksAt l d + Xs) *
              ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt j d)) =
            fun Xs => (∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt j d)) *
              φ (marksAt l d + Xs) from funext fun _ => mul_comm _ _,
          avgN_const_mul, avgN_shift_add, add_zero, mul_comm]
      simp_rw [hmul, ← mul_assoc, ← Finset.sum_mul, Finset.prod_insert hnotF]

theorem avgListFixed_prod_marks (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    ∀ (pairs : List (Idx × ℕ)) (rest : List Idx) (μ : ℝ≥0) (K : ℕ),
      (pairs.map Prod.fst ++ rest).Nodup →
      ∀ (d : Multiset View),
        avgListFixed (fun e => avgListSmK μ K (fun e' =>
            ∏ l ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt l e')) rest e) pairs d =
          (∏ p ∈ pairs.toFinset, avgN φ p.2 (marksAt p.1 d)) *
            ∏ l ∈ rest.toFinset, ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n (marksAt l d) := by
  intro pairs
  induction pairs with
  | nil =>
      intro rest μ K hnd d
      simp only [List.map_nil, List.nil_append, List.toFinset_nil, Finset.prod_empty, one_mul, avgListFixed]
      exact avgListSmK_prod_marks μ K φ rest hnd d
  | cons p pairs ih =>
      intro rest μ K hnd d
      rcases p with ⟨l, n⟩
      simp only [List.map_cons, List.cons_append] at hnd ⊢
      obtain ⟨hnot_all, hnd'⟩ := List.nodup_cons.1 hnd
      have hnot_p : l ∉ pairs.map Prod.fst := fun h => hnot_all (List.mem_append_left rest h)
      have hnot_r : l ∉ rest := fun h => hnot_all (List.mem_append_right _ h)
      have hnotF : l ∉ (pairs.map Prod.fst ++ rest).toFinset := by simpa using hnot_all
      have hp_not : (l, n) ∉ pairs.toFinset := fun hm =>
        hnot_p (List.mem_map.2 ⟨(l, n), List.mem_toFinset.1 hm, rfl⟩)
      simp only [avgListFixed]
      have hl_sm : ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
          avgListSmK μ K (fun e => φ (marksAt l e) * g e) rest d0 =
            φ (marksAt l d0) * avgListSmK μ K g rest d0 := by
        have hgen : ∀ (t : List Idx), l ∉ t → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
            avgListSmK μ K (fun e => φ (marksAt l e) * g e) t d0 = φ (marksAt l d0) * avgListSmK μ K g t d0 := by
          intro t
          induction t with
          | nil => intro _ _ _; rfl
          | cons b t' iht =>
              intro hnt g d0
              have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
              have hnt' : l ∉ t' := fun hm => hnt (List.mem_cons_of_mem b hm)
              simp only [avgListSmK]
              have hst : ∀ m, avgN (fun Ys => avgListSmK μ K (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) m 0 =
                  φ (marksAt l d0) * avgN (fun Ys => avgListSmK μ K g t' (d0 + Ys.map (b, ·))) m 0 := fun m => by
                have hf : (fun Ys : Multiset (FTree → FLeaf) =>
                      avgListSmK μ K (fun e => φ (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) =
                    fun Ys => φ (marksAt l d0) * avgListSmK μ K g t' (d0 + Ys.map (b, ·)) := funext fun Ys => by
                  rw [iht hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
                rw [hf, avgN_const_mul]
              simp_rw [hst]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        exact hgen rest hnot_r
      have hl_fix : ∀ (ps : List (Idx × ℕ)), l ∉ ps.map Prod.fst → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
          avgListFixed (fun e => φ (marksAt l e) * g e) ps d0 =
            φ (marksAt l d0) * avgListFixed g ps d0 := by
        intro ps
        induction ps with
        | nil => intro _ _ _; rfl
        | cons q ps' ihp =>
            intro hnt g d0
            rcases q with ⟨b, m⟩
            have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
            have hnt' : l ∉ ps'.map Prod.fst := fun hm => hnt (List.mem_cons_of_mem b hm)
            simp only [avgListFixed]
            have hf : (fun Ys : Multiset (FTree → FLeaf) =>
                  avgListFixed (fun e => φ (marksAt l e) * g e) ps' (d0 + Ys.map (b, ·))) =
                fun Ys => φ (marksAt l d0) * avgListFixed g ps' (d0 + Ys.map (b, ·)) := funext fun Ys => by
              rw [ihp hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
            rw [hf, avgN_const_mul]
      have hrew : (fun e : Multiset View => avgListSmK μ K (fun e' =>
            ∏ j ∈ (l :: (pairs.map Prod.fst ++ rest)).toFinset, φ (marksAt j e')) rest e) =
          fun e => φ (marksAt l e) * avgListSmK μ K (fun e' =>
            ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt j e')) rest e := funext fun e => by
        have h1 : (fun e' : Multiset View => ∏ j ∈ (l :: (pairs.map Prod.fst ++ rest)).toFinset, φ (marksAt j e')) =
            fun e' => φ (marksAt l e') * ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt j e') :=
          funext fun e' => by rw [List.toFinset_cons, Finset.prod_insert hnotF]
        rw [h1, hl_sm]
      rw [hrew]
      have hpt : ∀ Xs : Multiset (FTree → FLeaf),
          avgListFixed (fun e => φ (marksAt l e) * avgListSmK μ K (fun e' =>
              ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ (marksAt j e')) rest e) pairs (d + Xs.map (l, ·)) =
          φ (marksAt l d + Xs) * ((∏ q ∈ pairs.toFinset, avgN φ q.2 (marksAt q.1 d)) *
            ∏ j ∈ rest.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt j d)) := fun Xs => by
        rw [hl_fix pairs hnot_p, marksAt_add_map_eq, ite_eq_left rfl, ih rest μ K hnd']
        congr 1
        congr 1
        · refine Finset.prod_congr rfl fun q hq => ?_
          have hne : l ≠ q.1 := fun heq => hnot_p (heq ▸ List.mem_map.2 ⟨q, List.mem_toFinset.1 hq, rfl⟩)
          rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : l ≠ j := fun heq => hnot_r (heq ▸ List.mem_toFinset.1 hj)
          rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
      simp_rw [hpt]
      set R := (∏ q ∈ pairs.toFinset, avgN φ q.2 (marksAt q.1 d)) *
        ∏ j ∈ rest.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt j d)
      rw [show (fun Xs => φ (marksAt l d + Xs) * R) = fun Xs => R * φ (marksAt l d + Xs) from
        funext fun _ => mul_comm _ _, avgN_const_mul, avgN_shift_add, add_zero,
        List.toFinset_cons, Finset.prod_insert hp_not]; ring

theorem cell_allIdx_split (c : Cell) (_hc : cellSum c ≤ 2 ^ subtreeHeight) :
    (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c = allIdx := by
  unfold cellFixedPairs cellSmIdxs cellSum
  simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id']
  have h1 : ∀ (L : List Idx) (a b : ℕ), L.take a ++ (L.drop a).take b = L.take (a + b) := fun L a b => by
    rw [← List.take_add]
  rw [h1 allIdx (n4Of c) c.2.1, h1 allIdx (n4Of c + c.2.1) c.2.2.1,
    h1 allIdx (n4Of c + c.2.1 + c.2.2.1) c.2.2.2.1,
    h1 allIdx (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1) c.2.2.2.2, List.take_append_drop]

/-- Exact factorization of products of per-index functions under `cellExpect μ c`! -/
theorem cellExpect_prod_marks (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    cellExpect μ c (fun d => ∏ l : Idx, φ (marksAt l d)) =
      avgN φ 4 0 ^ n4Of c * avgN φ 5 0 ^ c.2.1 * avgN φ 6 0 ^ c.2.2.1 *
      avgN φ 7 0 ^ c.2.2.2.1 * avgN φ 8 0 ^ c.2.2.2.2 *
        smAvgK μ (smCut c) φ ^ (2 ^ subtreeHeight - cellSum c) := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; exact allIdx_nodup
  have huniv : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).toFinset = Finset.univ := by
    rw [hsplit]; unfold allIdx; ext x; simp
  unfold cellExpect
  have hrew : (fun d : Multiset View => ∏ l : Idx, φ (marksAt l d)) =
      fun d => ∏ l ∈ ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).toFinset, φ (marksAt l d) := by
    rw [huniv]
  rw [hrew, avgListFixed_prod_marks φ (cellFixedPairs c) (cellSmIdxs c) μ (smCut c) hnd 0]
  simp only [marksAt_zero]
  have hsm : ∏ _l ∈ (cellSmIdxs c).toFinset, ∑ n ∈ Finset.range (smCut c), pCondK μ (smCut c) n * avgN φ n 0 =
      smAvgK μ (smCut c) φ ^ (2 ^ subtreeHeight - cellSum c) := by
    rw [Finset.prod_const, List.toFinset_card_of_nodup (List.nodup_append.1 hnd).2.1]
    unfold cellSmIdxs smAvgK
    rw [List.length_drop, allIdx_length]
  rw [hsm]
  congr 1
  have hnd_p : (cellFixedPairs c).Nodup := by
    have h1 := (List.nodup_append.1 hnd).1
    exact List.Nodup.of_map Prod.fst h1
  rw [List.prod_toFinset _ hnd_p]
  unfold cellFixedPairs
  have hlen_a := allIdx_length
  have hlen : (allIdx.take (n4Of c)).length = n4Of c ∧
      ((allIdx.drop (n4Of c)).take c.2.1).length = c.2.1 ∧
      ((allIdx.drop (n4Of c + c.2.1)).take c.2.2.1).length = c.2.2.1 ∧
      ((allIdx.drop (n4Of c + c.2.1 + c.2.2.1)).take c.2.2.2.1).length = c.2.2.2.1 ∧
      ((allIdx.drop (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2).length = c.2.2.2.2 := by
    unfold cellSum at hc
    simp only [List.length_take, List.length_drop, hlen_a]
    omega
  simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, List.map_const',
    List.prod_replicate, hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2.1, hlen.2.2.2.2]

/-- Exact linearity of sums of per-index functions under `cellExpect μ c`! -/
theorem cellExpect_sum_marks (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d)) =
      (n4Of c : ℝ≥0∞) * avgN φ 4 0 + (c.2.1 : ℝ≥0∞) * avgN φ 5 0 + (c.2.2.1 : ℝ≥0∞) * avgN φ 6 0 +
      (c.2.2.2.1 : ℝ≥0∞) * avgN φ 7 0 + (c.2.2.2.2 : ℝ≥0∞) * avgN φ 8 0 +
      ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvgK μ (smCut c) φ := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; exact allIdx_nodup
  have hsum_ce : ∀ (S : Finset Idx) (g : Idx → Multiset View → ℝ≥0∞),
      cellExpect μ c (fun d => ∑ l ∈ S, g l d) = ∑ l ∈ S, cellExpect μ c (g l) := fun S g => by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact cellExpect_const μ c 0
    | insert a s ha ih =>
        have h1 : (fun d => ∑ l ∈ insert a s, g l d) = fun d => g a d + ∑ l ∈ s, g l d :=
          funext fun d => Finset.sum_insert ha
        rw [h1, cellExpect_add, ih, Finset.sum_insert ha]
  rw [hsum_ce]
  set K := smCut c with hK_def
  have hKpos : 0 < K := smCut_pos c
  have hone : ∀ l0 : Idx,
      cellExpect μ c (fun d => φ (marksAt l0 d)) =
        if l0 ∈ allIdx.take (n4Of c) then avgN φ 4 0
        else if l0 ∈ (allIdx.drop (n4Of c)).take c.2.1 then avgN φ 5 0
        else if l0 ∈ (allIdx.drop (n4Of c + c.2.1)).take c.2.2.1 then avgN φ 6 0
        else if l0 ∈ (allIdx.drop (n4Of c + c.2.1 + c.2.2.1)).take c.2.2.2.1 then avgN φ 7 0
        else if l0 ∈ (allIdx.drop (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2 then avgN φ 8 0
        else smAvgK μ K φ := fun l0 => by
    have hsm1 : ∀ (t : List Idx), t.Nodup → ∀ (d : Multiset View),
        avgListSmK μ K (fun e => φ (marksAt l0 e)) t d =
          if l0 ∈ t then ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n (marksAt l0 d)
          else φ (marksAt l0 d) := by
      intro t
      induction t with
      | nil => intro _ d; simp [avgListSmK]
      | cons b t' iht =>
          intro hnt d
          obtain ⟨hnb, hnt'⟩ := List.nodup_cons.1 hnt
          simp only [avgListSmK]
          by_cases hbl : b = l0
          · subst hbl
            rw [ite_eq_left List.mem_cons_self]
            refine Finset.sum_congr rfl fun n _ => ?_
            congr 1
            have hf : (fun Xs : Multiset (FTree → FLeaf) =>
                  avgListSmK μ K (fun e => φ (marksAt b e)) t' (d + Xs.map (b, ·))) =
                fun Xs => φ (marksAt b d + Xs) := funext fun Xs => by
              rw [iht hnt', ite_eq_right hnb, marksAt_add_map_eq, ite_eq_left rfl]
            rw [hf, avgN_shift_add, add_zero]
          · have hmem : (l0 ∈ b :: t') ↔ (l0 ∈ t') := by simp [Ne.symm hbl]
            simp only [hmem]
            have hf : ∀ n, avgN (fun Xs => avgListSmK μ K (fun e => φ (marksAt l0 e)) t' (d + Xs.map (b, ·))) n 0 =
                if l0 ∈ t' then ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt l0 d)
                else φ (marksAt l0 d) := fun n => by
              have hfun : (fun Xs : Multiset (FTree → FLeaf) =>
                    avgListSmK μ K (fun e => φ (marksAt l0 e)) t' (d + Xs.map (b, ·))) =
                  fun _ => if l0 ∈ t' then ∑ m ∈ Finset.range K, pCondK μ K m * avgN φ m (marksAt l0 d)
                    else φ (marksAt l0 d) := funext fun Xs => by
                rw [iht hnt', marksAt_add_map_eq, ite_eq_right hbl, add_zero]
              rw [hfun, avgN_const]
            simp_rw [hf, ← Finset.sum_mul, sum_pCondK μ hKpos, one_mul]
    have hfix1 : ∀ (ps : List (Idx × ℕ)), (ps.map Prod.fst).Nodup →
        ∀ (g : Multiset (FTree → FLeaf) → ℝ≥0∞) (d : Multiset View),
          avgListFixed (fun e => g (marksAt l0 e)) ps d =
            match ps.find? (fun p => decide (p.1 = l0)) with
            | some (_, n) => avgN g n (marksAt l0 d)
            | none => g (marksAt l0 d) := by
      intro ps
      induction ps with
      | nil => intro _ g d; simp [avgListFixed]
      | cons q ps' ihp =>
          intro hnp g d
          rcases q with ⟨b, n⟩
          obtain ⟨hnb, hnp'⟩ := List.nodup_cons.1 hnp
          simp only [avgListFixed, List.find?_cons]
          by_cases hbl : b = l0
          · subst hbl
            simp only [decide_true]
            have hf : (fun Xs : Multiset (FTree → FLeaf) =>
                  avgListFixed (fun e => g (marksAt b e)) ps' (d + Xs.map (b, ·))) =
                fun Xs => g (marksAt b d + Xs) := funext fun Xs => by
              rw [ihp hnp' g]
              have hnone : ps'.find? (fun p => decide (p.1 = b)) = none :=
                List.find?_eq_none.2 fun p hp => by
                  simp only [decide_eq_true_eq]
                  exact fun heq => hnb (heq ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
              rw [hnone, marksAt_add_map_eq, ite_eq_left rfl]
            rw [hf, avgN_shift_add, add_zero]
          · simp only [decide_eq_false hbl]
            have hf : (fun Xs : Multiset (FTree → FLeaf) =>
                  avgListFixed (fun e => g (marksAt l0 e)) ps' (d + Xs.map (b, ·))) =
                fun _ => match ps'.find? (fun p => decide (p.1 = l0)) with
                  | some (_, m) => avgN g m (marksAt l0 d)
                  | none => g (marksAt l0 d) := funext fun Xs => by
              rw [ihp hnp' g, marksAt_add_map_eq, ite_eq_right hbl, add_zero]
            rw [hf, avgN_const]
    unfold cellExpect
    rw [← hK_def]
    have hsm_nd : (cellSmIdxs c).Nodup := (List.nodup_append.1 hnd).2.1
    have hfix_nd : ((cellFixedPairs c).map Prod.fst).Nodup := (List.nodup_append.1 hnd).1
    have hdisj := (List.nodup_append.1 hnd).2.2
    have hsm_eq : (fun d : Multiset View => avgListSmK μ K (fun e => φ (marksAt l0 e)) (cellSmIdxs c) d) =
        fun d => (fun Xs => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n Xs else φ Xs)
          (marksAt l0 d) := funext fun d => hsm1 (cellSmIdxs c) hsm_nd d
    rw [hsm_eq, hfix1 (cellFixedPairs c) hfix_nd
      (fun Xs => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n Xs else φ Xs) 0, marksAt_zero]
    set L4 := allIdx.take (n4Of c)
    set L6 := (allIdx.drop (n4Of c)).take c.2.1
    set L7 := (allIdx.drop (n4Of c + c.2.1)).take c.2.2.1
    set L8 := (allIdx.drop (n4Of c + c.2.1 + c.2.2.1)).take c.2.2.2.1
    set L9 := (allIdx.drop (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2
    have hfind_map : ∀ (L : List Idx) (k : ℕ),
        (L.map (·, k)).find? (fun p => decide (p.1 = l0)) = if l0 ∈ L then some (l0, k) else none := fun L k => by
      induction L with
      | nil => simp
      | cons a L ihL =>
          simp only [List.map_cons, List.find?_cons]
          by_cases h : a = l0
          · subst h; simp
          · simp [h, ihL, Ne.symm h]
    have hfind_app : ∀ (A B : List (Idx × ℕ)),
        (A ++ B).find? (fun p => decide (p.1 = l0)) =
          match A.find? (fun p => decide (p.1 = l0)) with
          | some x => some x
          | none => B.find? (fun p => decide (p.1 = l0)) := fun A B => by
      induction A with
      | nil => rfl
      | cons a A ihA =>
          simp only [List.cons_append, List.find?_cons]
          cases decide (a.1 = l0) <;> simp [ihA]
    have hmem_all : l0 ∈ (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c := by
      rw [hsplit]; unfold allIdx; exact Finset.mem_toList.2 (Finset.mem_univ l0)
    have hmem_fix : l0 ∈ L4 ∨ l0 ∈ L6 ∨ l0 ∈ L7 ∨ l0 ∈ L8 ∨ l0 ∈ L9 → l0 ∉ cellSmIdxs c := fun hm hsm => by
      have h1 : l0 ∈ (cellFixedPairs c).map Prod.fst := by
        unfold cellFixedPairs; simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id',
          List.mem_append]; tauto
      exact hdisj l0 h1 l0 hsm rfl
    have hnot_fix : l0 ∉ L4 → l0 ∉ L6 → l0 ∉ L7 → l0 ∉ L8 → l0 ∉ L9 → l0 ∈ cellSmIdxs c := fun h4 h6 h7 h8 h9 => by
      rcases List.mem_append.1 hmem_all with hf | hs
      · unfold cellFixedPairs at hf
        simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id', List.mem_append] at hf
        tauto
      · exact hs
    unfold cellFixedPairs
    rw [hfind_app, hfind_app, hfind_app, hfind_app, hfind_map, hfind_map, hfind_map, hfind_map, hfind_map]
    change (match
      match
        match
          match
            match if l0 ∈ L4 then some (l0, 4) else none with
            | some x => some x
            | none => if l0 ∈ L6 then some (l0, 5) else none with
          | some x => some x
          | none => if l0 ∈ L7 then some (l0, 6) else none with
        | some x => some x
        | none => if l0 ∈ L8 then some (l0, 7) else none with
      | some x => some x
      | none => if l0 ∈ L9 then some (l0, 8) else none with
    | some (_, n) => avgN (fun Xs => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n Xs else φ Xs) n 0
    | none => if l0 ∈ cellSmIdxs c then ∑ n ∈ Finset.range K, pCondK μ K n * avgN φ n 0 else φ 0) = _
    by_cases h4 : l0 ∈ L4
    · simp [h4, hmem_fix (Or.inl h4)]
    · by_cases h6 : l0 ∈ L6
      · simp [h4, h6, hmem_fix (Or.inr (Or.inl h6))]
      · by_cases h7 : l0 ∈ L7
        · simp [h4, h6, h7, hmem_fix (Or.inr (Or.inr (Or.inl h7)))]
        · by_cases h8 : l0 ∈ L8
          · simp [h4, h6, h7, h8, hmem_fix (Or.inr (Or.inr (Or.inr (Or.inl h8))))]
          · by_cases h9 : l0 ∈ L9
            · simp [h4, h6, h7, h8, h9, hmem_fix (Or.inr (Or.inr (Or.inr (Or.inr h9))))]
            · simp [h4, h6, h7, h8, h9, hnot_fix h4 h6 h7 h8 h9, smAvgK]
  simp_rw [hone]
  have hsum_all : ∀ g : Idx → ℝ≥0∞, ∑ l : Idx, g l = (allIdx.map g).sum := fun g => by
    unfold allIdx; rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  let L4 := allIdx.take (n4Of c)
  let L6 := (allIdx.drop (n4Of c)).take c.2.1
  let L7 := (allIdx.drop (n4Of c + c.2.1)).take c.2.2.1
  let L8 := (allIdx.drop (n4Of c + c.2.1 + c.2.2.1)).take c.2.2.2.1
  let L9 := (allIdx.drop (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2
  have hrew_l : (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c = L4 ++ L6 ++ L7 ++ L8 ++ L9 ++ cellSmIdxs c := by
    unfold cellFixedPairs; simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id']; rfl
  have hdisj6 : (L4 ++ L6 ++ L7 ++ L8 ++ L9 ++ cellSmIdxs c).Nodup := hrew_l ▸ hnd
  have hall_eq : allIdx = L4 ++ L6 ++ L7 ++ L8 ++ L9 ++ cellSmIdxs c := hsplit.symm.trans hrew_l
  rw [hsum_all]
  conv_lhs => arg 1; arg 2; rw [hall_eq]
  simp only [List.map_append, List.sum_append]
  have hlen_a := allIdx_length
  unfold cellSum at hc
  have hl4 : L4.length = n4Of c := by simp [L4, hlen_a]; omega
  have hl6 : L6.length = c.2.1 := by simp [L6, hlen_a]; omega
  have hl7 : L7.length = c.2.2.1 := by simp [L7, hlen_a]; omega
  have hl8 : L8.length = c.2.2.2.1 := by simp [L8, hlen_a]; omega
  have hl9 : L9.length = c.2.2.2.2 := by simp [L9, hlen_a]; omega
  have hlsm : (cellSmIdxs c).length = 2 ^ subtreeHeight - cellSum c := by
    unfold cellSmIdxs cellSum; simp [hlen_a]
  have hnd46789 := (List.nodup_append.1 hdisj6).1
  have hnd4678 := (List.nodup_append.1 hnd46789).1
  have hnd467 := (List.nodup_append.1 hnd4678).1
  have hnd46 := (List.nodup_append.1 hnd467).1
  have hd_sm := (List.nodup_append.1 hdisj6).2.2
  have hd_9 := (List.nodup_append.1 hnd46789).2.2
  have hd_8 := (List.nodup_append.1 hnd4678).2.2
  have hd_7 := (List.nodup_append.1 hnd467).2.2
  have hd_6 := (List.nodup_append.1 hnd46).2.2
  have hs4 : (L4.map fun l0 => if l0 ∈ L4 then avgN φ 4 0 else if l0 ∈ L6 then avgN φ 5 0
      else if l0 ∈ L7 then avgN φ 6 0 else if l0 ∈ L8 then avgN φ 7 0
      else if l0 ∈ L9 then avgN φ 8 0 else smAvgK μ K φ).sum = (n4Of c : ℝ≥0∞) * avgN φ 4 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 4 0) (fun l hl => by simp [hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl4]
  have hs6 : (L6.map fun l0 => if l0 ∈ L4 then avgN φ 4 0 else if l0 ∈ L6 then avgN φ 5 0
      else if l0 ∈ L7 then avgN φ 6 0 else if l0 ∈ L8 then avgN φ 7 0
      else if l0 ∈ L9 then avgN φ 8 0 else smAvgK μ K φ).sum = (c.2.1 : ℝ≥0∞) * avgN φ 5 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 5 0) (fun l hl => by
        have hnot4 : l ∉ L4 := fun h4 => hd_6 l h4 l hl rfl
        simp [hnot4, hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl6]
  have hs7 : (L7.map fun l0 => if l0 ∈ L4 then avgN φ 4 0 else if l0 ∈ L6 then avgN φ 5 0
      else if l0 ∈ L7 then avgN φ 6 0 else if l0 ∈ L8 then avgN φ 7 0
      else if l0 ∈ L9 then avgN φ 8 0 else smAvgK μ K φ).sum = (c.2.2.1 : ℝ≥0∞) * avgN φ 6 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 6 0) (fun l hl => by
        have hnot4 : l ∉ L4 := fun h4 => hd_7 l (List.mem_append_left L6 h4) l hl rfl
        have hnot6 : l ∉ L6 := fun h6 => hd_7 l (List.mem_append_right L4 h6) l hl rfl
        simp [hnot4, hnot6, hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl7]
  have hs8 : (L8.map fun l0 => if l0 ∈ L4 then avgN φ 4 0 else if l0 ∈ L6 then avgN φ 5 0
      else if l0 ∈ L7 then avgN φ 6 0 else if l0 ∈ L8 then avgN φ 7 0
      else if l0 ∈ L9 then avgN φ 8 0 else smAvgK μ K φ).sum = (c.2.2.2.1 : ℝ≥0∞) * avgN φ 7 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 7 0) (fun l hl => by
        have hnot4 : l ∉ L4 := fun h4 => hd_8 l (List.mem_append_left L7 (List.mem_append_left L6 h4)) l hl rfl
        have hnot6 : l ∉ L6 := fun h6 => hd_8 l (List.mem_append_left L7 (List.mem_append_right L4 h6)) l hl rfl
        have hnot7 : l ∉ L7 := fun h7 => hd_8 l (List.mem_append_right _ h7) l hl rfl
        simp [hnot4, hnot6, hnot7, hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl8]
  have hs9 : (L9.map fun l0 => if l0 ∈ L4 then avgN φ 4 0 else if l0 ∈ L6 then avgN φ 5 0
      else if l0 ∈ L7 then avgN φ 6 0 else if l0 ∈ L8 then avgN φ 7 0
      else if l0 ∈ L9 then avgN φ 8 0 else smAvgK μ K φ).sum = (c.2.2.2.2 : ℝ≥0∞) * avgN φ 8 0 := by
    rw [List.map_congr_left (g := fun _ => avgN φ 8 0) (fun l hl => by
        have hnot4 : l ∉ L4 := fun h4 => hd_9 l (List.mem_append_left L8 (List.mem_append_left L7 (List.mem_append_left L6 h4))) l hl rfl
        have hnot6 : l ∉ L6 := fun h6 => hd_9 l (List.mem_append_left L8 (List.mem_append_left L7 (List.mem_append_right L4 h6))) l hl rfl
        have hnot7 : l ∉ L7 := fun h7 => hd_9 l (List.mem_append_left L8 (List.mem_append_right _ h7)) l hl rfl
        have hnot8 : l ∉ L8 := fun h8 => hd_9 l (List.mem_append_right _ h8) l hl rfl
        simp [hnot4, hnot6, hnot7, hnot8, hl]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hl9]
  have hssm : ((cellSmIdxs c).map fun l0 => if l0 ∈ L4 then avgN φ 4 0 else if l0 ∈ L6 then avgN φ 5 0
      else if l0 ∈ L7 then avgN φ 6 0 else if l0 ∈ L8 then avgN φ 7 0
      else if l0 ∈ L9 then avgN φ 8 0 else smAvgK μ K φ).sum =
      ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvgK μ K φ := by
    rw [List.map_congr_left (g := fun _ => smAvgK μ K φ) (fun l hl => by
        have hnot4 : l ∉ L4 := fun h4 => hd_sm l (List.mem_append_left L9 (List.mem_append_left L8 (List.mem_append_left L7 (List.mem_append_left L6 h4)))) l hl rfl
        have hnot6 : l ∉ L6 := fun h6 => hd_sm l (List.mem_append_left L9 (List.mem_append_left L8 (List.mem_append_left L7 (List.mem_append_right L4 h6)))) l hl rfl
        have hnot7 : l ∉ L7 := fun h7 => hd_sm l (List.mem_append_left L9 (List.mem_append_left L8 (List.mem_append_right _ h7))) l hl rfl
        have hnot8 : l ∉ L8 := fun h8 => hd_sm l (List.mem_append_left L9 (List.mem_append_right _ h8)) l hl rfl
        have hnot9 : l ∉ L9 := fun h9 => hd_sm l (List.mem_append_right _ h9) l hl rfl
        simp [hnot4, hnot6, hnot7, hnot8, hnot9]),
      List.map_const', List.sum_replicate, nsmul_eq_mul, hlsm]
  rw [hs4, hs6, hs7, hs8, hs9, hssm]

/-- Indexed product factorization for `avgListSmK`. -/
theorem avgListSmK_prod_marks_idx (μ : ℝ≥0) (K : ℕ) (φ : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞) :
    ∀ (ls : List Idx), ls.Nodup → ∀ (d : Multiset View),
      avgListSmK μ K (fun e => ∏ l ∈ ls.toFinset, φ l (marksAt l e)) ls d =
        ∏ l ∈ ls.toFinset, ∑ n ∈ Finset.range K, pCondK μ K n * avgN (φ l) n (marksAt l d)
  | [], _, _ => by simp [avgListSmK]
  | l :: ls, hnd, d => by
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
      have hnotF : l ∉ ls.toFinset := by simpa using hnot
      simp only [avgListSmK, List.toFinset_cons]
      have hpt : ∀ (Xs : Multiset (FTree → FLeaf)),
          avgListSmK μ K (fun e => ∏ j ∈ insert l ls.toFinset, φ j (marksAt j e)) ls (d + Xs.map (l, ·)) =
          φ l (marksAt l d + Xs) * ∏ j ∈ ls.toFinset, ∑ n ∈ Finset.range K, pCondK μ K n * avgN (φ j) n (marksAt j d) := fun Xs => by
        have hl_inv : ∀ (t : List Idx), l ∉ t → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
            avgListSmK μ K (fun e => φ l (marksAt l e) * g e) t d0 =
              φ l (marksAt l d0) * avgListSmK μ K g t d0 := by
          intro t
          induction t with
          | nil => intro _ _ _; rfl
          | cons b t' iht =>
              intro hnt g d0
              have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
              have hnt' : l ∉ t' := fun hm => hnt (List.mem_cons_of_mem b hm)
              simp only [avgListSmK]
              have hstep : ∀ n : ℕ,
                  avgN (fun Ys => avgListSmK μ K (fun e => φ l (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) n 0 =
                  φ l (marksAt l d0) * avgN (fun Ys => avgListSmK μ K g t' (d0 + Ys.map (b, ·))) n 0 := fun n => by
                have hfun : (fun Ys : Multiset (FTree → FLeaf) =>
                      avgListSmK μ K (fun e => φ l (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) =
                    fun Ys => φ l (marksAt l d0) * avgListSmK μ K g t' (d0 + Ys.map (b, ·)) := funext fun Ys => by
                  rw [iht hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
                rw [hfun, avgN_const_mul]
              simp_rw [hstep]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hrew : (fun e : Multiset View => ∏ j ∈ insert l ls.toFinset, φ j (marksAt j e)) =
            fun e => φ l (marksAt l e) * ∏ j ∈ ls.toFinset, φ j (marksAt j e) :=
          funext fun e => Finset.prod_insert hnotF
        rw [hrew, hl_inv ls hnot, marksAt_add_map_eq, ite_eq_left rfl, avgListSmK_prod_marks_idx μ K φ ls hnd']
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : l ≠ j := fun heq => hnotF (heq ▸ hj)
        rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
      simp_rw [hpt]
      have hmul : ∀ n : ℕ,
          avgN (fun Xs => φ l (marksAt l d + Xs) *
            ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN (φ j) m (marksAt j d)) n 0 =
          avgN (φ l) n (marksAt l d) *
            ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN (φ j) m (marksAt j d) := fun n => by
        rw [show (fun Xs => φ l (marksAt l d + Xs) *
              ∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN (φ j) m (marksAt j d)) =
            fun Xs => (∏ j ∈ ls.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN (φ j) m (marksAt j d)) *
              φ l (marksAt l d + Xs) from funext fun _ => mul_comm _ _,
          avgN_const_mul, avgN_shift_add, add_zero, mul_comm]
      simp_rw [hmul, ← mul_assoc, ← Finset.sum_mul, Finset.prod_insert hnotF]

/-- Indexed product factorization for `avgListFixed`. -/
theorem avgListFixed_prod_marks_idx (φ : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞) :
    ∀ (pairs : List (Idx × ℕ)) (rest : List Idx) (μ : ℝ≥0) (K : ℕ),
      (pairs.map Prod.fst ++ rest).Nodup →
      ∀ (d : Multiset View),
        avgListFixed (fun e => avgListSmK μ K (fun e' =>
            ∏ l ∈ (pairs.map Prod.fst ++ rest).toFinset, φ l (marksAt l e')) rest e) pairs d =
          (∏ p ∈ pairs.toFinset, avgN (φ p.1) p.2 (marksAt p.1 d)) *
            ∏ l ∈ rest.toFinset, ∑ n ∈ Finset.range K, pCondK μ K n * avgN (φ l) n (marksAt l d) := by
  intro pairs
  induction pairs with
  | nil =>
      intro rest μ K hnd d
      simp only [List.map_nil, List.nil_append, List.toFinset_nil, Finset.prod_empty, one_mul, avgListFixed]
      exact avgListSmK_prod_marks_idx μ K φ rest hnd d
  | cons p pairs ih =>
      intro rest μ K hnd d
      rcases p with ⟨l, n⟩
      simp only [List.map_cons, List.cons_append] at hnd ⊢
      obtain ⟨hnot_all, hnd'⟩ := List.nodup_cons.1 hnd
      have hnot_p : l ∉ pairs.map Prod.fst := fun h => hnot_all (List.mem_append_left rest h)
      have hnot_r : l ∉ rest := fun h => hnot_all (List.mem_append_right _ h)
      have hnotF : l ∉ (pairs.map Prod.fst ++ rest).toFinset := by simpa using hnot_all
      have hp_not : (l, n) ∉ pairs.toFinset := fun hm =>
        hnot_p (List.mem_map.2 ⟨(l, n), List.mem_toFinset.1 hm, rfl⟩)
      simp only [avgListFixed]
      have hl_sm : ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
          avgListSmK μ K (fun e => φ l (marksAt l e) * g e) rest d0 =
            φ l (marksAt l d0) * avgListSmK μ K g rest d0 := by
        have hgen : ∀ (t : List Idx), l ∉ t → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
            avgListSmK μ K (fun e => φ l (marksAt l e) * g e) t d0 = φ l (marksAt l d0) * avgListSmK μ K g t d0 := by
          intro t
          induction t with
          | nil => intro _ _ _; rfl
          | cons b t' iht =>
              intro hnt g d0
              have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
              have hnt' : l ∉ t' := fun hm => hnt (List.mem_cons_of_mem b hm)
              simp only [avgListSmK]
              have hst : ∀ m, avgN (fun Ys => avgListSmK μ K (fun e => φ l (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) m 0 =
                  φ l (marksAt l d0) * avgN (fun Ys => avgListSmK μ K g t' (d0 + Ys.map (b, ·))) m 0 := fun m => by
                have hf : (fun Ys : Multiset (FTree → FLeaf) =>
                      avgListSmK μ K (fun e => φ l (marksAt l e) * g e) t' (d0 + Ys.map (b, ·))) =
                    fun Ys => φ l (marksAt l d0) * avgListSmK μ K g t' (d0 + Ys.map (b, ·)) := funext fun Ys => by
                  rw [iht hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
                rw [hf, avgN_const_mul]
              simp_rw [hst]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        exact hgen rest hnot_r
      have hl_fix : ∀ (ps : List (Idx × ℕ)), l ∉ ps.map Prod.fst → ∀ (g : Multiset View → ℝ≥0∞) (d0 : Multiset View),
          avgListFixed (fun e => φ l (marksAt l e) * g e) ps d0 =
            φ l (marksAt l d0) * avgListFixed g ps d0 := by
        intro ps
        induction ps with
        | nil => intro _ _ _; rfl
        | cons q ps' ihp =>
            intro hnt g d0
            rcases q with ⟨b, m⟩
            have hne : b ≠ l := fun heq => hnt (heq ▸ List.mem_cons_self)
            have hnt' : l ∉ ps'.map Prod.fst := fun hm => hnt (List.mem_cons_of_mem b hm)
            simp only [avgListFixed]
            have hf : (fun Ys : Multiset (FTree → FLeaf) =>
                  avgListFixed (fun e => φ l (marksAt l e) * g e) ps' (d0 + Ys.map (b, ·))) =
                fun Ys => φ l (marksAt l d0) * avgListFixed g ps' (d0 + Ys.map (b, ·)) := funext fun Ys => by
              rw [ihp hnt' g, marksAt_add_map_eq, ite_eq_right hne, add_zero]
            rw [hf, avgN_const_mul]
      have hrew : (fun e : Multiset View => avgListSmK μ K (fun e' =>
            ∏ j ∈ (l :: (pairs.map Prod.fst ++ rest)).toFinset, φ j (marksAt j e')) rest e) =
          fun e => φ l (marksAt l e) * avgListSmK μ K (fun e' =>
            ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ j (marksAt j e')) rest e := funext fun e => by
        have h1 : (fun e' : Multiset View => ∏ j ∈ (l :: (pairs.map Prod.fst ++ rest)).toFinset, φ j (marksAt j e')) =
            fun e' => φ l (marksAt l e') * ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ j (marksAt j e') :=
          funext fun e' => by rw [List.toFinset_cons, Finset.prod_insert hnotF]
        rw [h1, hl_sm]
      rw [hrew]
      have hpt : ∀ Xs : Multiset (FTree → FLeaf),
          avgListFixed (fun e => φ l (marksAt l e) * avgListSmK μ K (fun e' =>
              ∏ j ∈ (pairs.map Prod.fst ++ rest).toFinset, φ j (marksAt j e')) rest e) pairs (d + Xs.map (l, ·)) =
          φ l (marksAt l d + Xs) * ((∏ q ∈ pairs.toFinset, avgN (φ q.1) q.2 (marksAt q.1 d)) *
            ∏ j ∈ rest.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN (φ j) m (marksAt j d)) := fun Xs => by
        rw [hl_fix pairs hnot_p, marksAt_add_map_eq, ite_eq_left rfl, ih rest μ K hnd']
        congr 1
        congr 1
        · refine Finset.prod_congr rfl fun q hq => ?_
          have hne : l ≠ q.1 := fun heq => hnot_p (heq ▸ List.mem_map.2 ⟨q, List.mem_toFinset.1 hq, rfl⟩)
          rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : l ≠ j := fun heq => hnot_r (heq ▸ List.mem_toFinset.1 hj)
          rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]
      simp_rw [hpt]
      set R := (∏ q ∈ pairs.toFinset, avgN (φ q.1) q.2 (marksAt q.1 d)) *
        ∏ j ∈ rest.toFinset, ∑ m ∈ Finset.range K, pCondK μ K m * avgN (φ j) m (marksAt j d)
      rw [show (fun Xs => φ l (marksAt l d + Xs) * R) = fun Xs => R * φ l (marksAt l d + Xs) from
        funext fun _ => mul_comm _ _, avgN_const_mul, avgN_shift_add, add_zero,
        List.toFinset_cons, Finset.prod_insert hp_not]; ring

/-- Indexed product factorization under `cellExpect μ c`. -/
theorem cellExpect_prod_marks_idx (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (φ : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞) :
    cellExpect μ c (fun d => ∏ l : Idx, φ l (marksAt l d)) =
      (∏ p ∈ (cellFixedPairs c).toFinset, avgN (φ p.1) p.2 0) *
      (∏ l ∈ (cellSmIdxs c).toFinset, smAvgK μ (smCut c) (φ l)) := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; exact allIdx_nodup
  have huniv : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).toFinset = Finset.univ := by
    rw [hsplit]; unfold allIdx; ext x; simp
  unfold cellExpect
  have hrew : (fun d : Multiset View => ∏ l : Idx, φ l (marksAt l d)) =
      fun d => ∏ l ∈ ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).toFinset, φ l (marksAt l d) := by
    rw [huniv]
  rw [hrew, avgListFixed_prod_marks_idx φ (cellFixedPairs c) (cellSmIdxs c) μ (smCut c) hnd 0]
  simp only [marksAt_zero, smAvgK]

/-- Distinct bins are independent under `cellExpect μ c`. -/
theorem cellExpect_mul_ne (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (f g : Multiset (FTree → FLeaf) → ℝ≥0∞) {l₁ l₂ : Idx} (hne : l₁ ≠ l₂) :
    cellExpect μ c (fun d => f (marksAt l₁ d) * g (marksAt l₂ d)) =
      cellExpect μ c (fun d => f (marksAt l₁ d)) * cellExpect μ c (fun d => g (marksAt l₂ d)) := by
  have hKpos : 0 < smCut c := smCut_pos c
  have havg1 : ∀ n, avgN (fun _ => (1 : ℝ≥0∞)) n 0 = 1 := fun n => avgN_const (U := FTree → FLeaf) 1 n 0
  have hsm1 : smAvgK μ (smCut c) (fun _ => (1 : ℝ≥0∞)) = 1 := by
    unfold smAvgK; simp_rw [havg1, mul_one]; exact sum_pCondK μ hKpos
  let φ1 : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞ := fun l Ms => if l = l₁ then f Ms else 1
  let φ2 : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞ := fun l Ms => if l = l₂ then g Ms else 1
  let φ12 : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞ := fun l Ms => if l = l₁ then f Ms else if l = l₂ then g Ms else 1
  have hprod1 : (fun d => f (marksAt l₁ d)) = fun d => ∏ l : Idx, φ1 l (marksAt l d) := funext fun d => by
    simp [φ1]
  have hprod2 : (fun d => g (marksAt l₂ d)) = fun d => ∏ l : Idx, φ2 l (marksAt l d) := funext fun d => by
    simp [φ2]
  have hprod12 : (fun d => f (marksAt l₁ d) * g (marksAt l₂ d)) = fun d => ∏ l : Idx, φ12 l (marksAt l d) :=
    funext fun d => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁)]
      have hl2_mem : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase l₁) _ hl2_mem]
      have hrest : ∏ l ∈ (Finset.univ.erase l₁).erase l₂, φ12 l (marksAt l d) = 1 :=
        Finset.prod_eq_one fun l hl => by
          have h2 : l ≠ l₂ := (Finset.mem_erase.1 hl).1
          have h1 : l ≠ l₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
          simp [φ12, h1, h2]
      simp [φ12, hne.symm, hrest]
  rw [hprod12, hprod1, hprod2,
    cellExpect_prod_marks_idx μ c hc φ12,
    cellExpect_prod_marks_idx μ c hc φ1,
    cellExpect_prod_marks_idx μ c hc φ2]
  have hfix : ∏ p ∈ (cellFixedPairs c).toFinset, avgN (φ12 p.1) p.2 0 =
      (∏ p ∈ (cellFixedPairs c).toFinset, avgN (φ1 p.1) p.2 0) *
      (∏ p ∈ (cellFixedPairs c).toFinset, avgN (φ2 p.1) p.2 0) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases h1 : p.1 = l₁
    · simp [φ12, φ1, φ2, h1, hne, havg1]
    · by_cases h2 : p.1 = l₂
      · simp [φ12, φ1, φ2, h1, h2, hne.symm, havg1]
      · simp [φ12, φ1, φ2, h1, h2, havg1]
  have hsm : ∏ l ∈ (cellSmIdxs c).toFinset, smAvgK μ (smCut c) (φ12 l) =
      (∏ l ∈ (cellSmIdxs c).toFinset, smAvgK μ (smCut c) (φ1 l)) *
      (∏ l ∈ (cellSmIdxs c).toFinset, smAvgK μ (smCut c) (φ2 l)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases h1 : l = l₁
    · simp [φ12, φ1, φ2, h1, hne, hsm1]
    · by_cases h2 : l = l₂
      · simp [φ12, φ1, φ2, h1, h2, hne.symm, hsm1]
      · simp [φ12, φ1, φ2, h1, h2, hsm1]
  rw [hfix, hsm]; ring

/-- Exact second-moment / variance identity for independent per-index sums under `cellExpect μ c`:
`E[(∑ X_l)^2] + ∑ E[X_l]^2 = E[∑ X_l^2] + (E[∑ X_l])^2`. -/
theorem cellExpect_sum_sq_eq (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    cellExpect μ c (fun d => (∑ l : Idx, φ (marksAt l d)) ^ 2) +
      ∑ l : Idx, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2 =
    cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d) ^ 2) +
      cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d)) ^ 2 := by
  have hsum_ce : ∀ (S : Finset Idx) (g : Idx → Multiset View → ℝ≥0∞),
      cellExpect μ c (fun d => ∑ l ∈ S, g l d) = ∑ l ∈ S, cellExpect μ c (g l) := fun S g => by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact cellExpect_const μ c 0
    | insert a s ha ih =>
        have h1 : (fun d => ∑ l ∈ insert a s, g l d) = fun d => g a d + ∑ l ∈ s, g l d :=
          funext fun d => Finset.sum_insert ha
        rw [h1, cellExpect_add, ih, Finset.sum_insert ha]
  have hsq_expand : ∀ (f : Idx → ℝ≥0∞),
      (∑ l : Idx, f l) ^ 2 = (∑ l : Idx, f l ^ 2) + ∑ l₁ : Idx, ∑ l₂ ∈ Finset.univ.erase l₁, f l₁ * f l₂ := fun f => by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (fun l₂ => f l₁ * f l₂) (Finset.mem_univ l₁), sq]
  have hce_sq : cellExpect μ c (fun d => (∑ l : Idx, φ (marksAt l d)) ^ 2) =
      cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d) ^ 2) +
      ∑ l₁ : Idx, ∑ l₂ ∈ Finset.univ.erase l₁,
        cellExpect μ c (fun d => φ (marksAt l₁ d)) * cellExpect μ c (fun d => φ (marksAt l₂ d)) := by
    have h1 : (fun d => (∑ l : Idx, φ (marksAt l d)) ^ 2) =
        fun d => (∑ l : Idx, φ (marksAt l d) ^ 2) +
          ∑ l₁ : Idx, ∑ l₂ ∈ Finset.univ.erase l₁, φ (marksAt l₁ d) * φ (marksAt l₂ d) :=
      funext fun d => hsq_expand (fun l => φ (marksAt l d))
    rw [h1, cellExpect_add, hsum_ce Finset.univ (fun l₁ d => ∑ l₂ ∈ Finset.univ.erase l₁, φ (marksAt l₁ d) * φ (marksAt l₂ d))]
    congr 1
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [hsum_ce (Finset.univ.erase l₁) (fun l₂ d => φ (marksAt l₁ d) * φ (marksAt l₂ d))]
    refine Finset.sum_congr rfl fun l₂ hl₂ => ?_
    exact cellExpect_mul_ne μ c hc φ φ (Finset.mem_erase.1 hl₂).1.symm
  rw [hce_sq, hsum_ce Finset.univ (fun l d => φ (marksAt l d)), hsq_expand (fun l => cellExpect μ c (fun d => φ (marksAt l d)))]
  ring

/-- Sum of squared per-index means under `cellExpect μ c`. -/
theorem cellExpect_sum_sq_means (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    ∑ l : Idx, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2 =
      (n4Of c : ℝ≥0∞) * avgN φ 4 0 ^ 2 + (c.2.1 : ℝ≥0∞) * avgN φ 5 0 ^ 2 +
      (c.2.2.1 : ℝ≥0∞) * avgN φ 6 0 ^ 2 + (c.2.2.2.1 : ℝ≥0∞) * avgN φ 7 0 ^ 2 +
      (c.2.2.2.2 : ℝ≥0∞) * avgN φ 8 0 ^ 2 +
      ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvgK μ (smCut c) φ ^ 2 := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; exact allIdx_nodup
  have hKpos : 0 < smCut c := smCut_pos c
  have havg1 : ∀ n, avgN (fun _ => (1 : ℝ≥0∞)) n 0 = 1 := fun n => avgN_const (U := FTree → FLeaf) 1 n 0
  have hsm1 : smAvgK μ (smCut c) (fun _ => (1 : ℝ≥0∞)) = 1 := by
    unfold smAvgK; simp_rw [havg1, mul_one]; exact sum_pCondK μ hKpos
  -- Evaluate `cellExpect μ c (fun d => φ (marksAt l0 d))` via `cellExpect_prod_marks_idx`
  have hsingle : ∀ l0 : Idx,
      cellExpect μ c (fun d => φ (marksAt l0 d)) =
        (∏ p ∈ (cellFixedPairs c).toFinset, if p.1 = l0 then avgN φ p.2 0 else 1) *
        (∏ l ∈ (cellSmIdxs c).toFinset, if l = l0 then smAvgK μ (smCut c) φ else 1) := fun l0 => by
    let ψ : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞ := fun l Ms => if l = l0 then φ Ms else 1
    have hprod : (fun d => φ (marksAt l0 d)) = fun d => ∏ l : Idx, ψ l (marksAt l d) :=
      funext fun d => by simp [ψ]
    rw [hprod, cellExpect_prod_marks_idx μ c hc ψ]
    congr 1
    · refine Finset.prod_congr rfl fun p _ => by by_cases h : p.1 = l0 <;> simp [ψ, h, havg1]
    · refine Finset.prod_congr rfl fun l _ => by by_cases h : l = l0 <;> simp [ψ, h, hsm1]
  have hnd_fix := (List.nodup_append.1 hnd).1
  have hnd_sm := (List.nodup_append.1 hnd).2.1
  have hdisj := (List.nodup_append.1 hnd).2.2
  have hpair_val : ∀ p ∈ (cellFixedPairs c).toFinset,
      cellExpect μ c (fun d => φ (marksAt p.1 d)) = avgN φ p.2 0 := fun p hp => by
    rw [hsingle p.1]
    have hnot_sm : p.1 ∉ (cellSmIdxs c).toFinset := fun hsm =>
      hdisj p.1 (List.mem_map.2 ⟨p, List.mem_toFinset.1 hp, rfl⟩) p.1 (List.mem_toFinset.1 hsm) rfl
    have hsm_eq1 : ∏ l ∈ (cellSmIdxs c).toFinset, (if l = p.1 then smAvgK μ (smCut c) φ else 1) = 1 :=
      Finset.prod_eq_one fun l hl => by
        have hne : l ≠ p.1 := fun heq => hnot_sm (heq ▸ hl)
        simp [hne]
    have hfix_eq : ∏ q ∈ (cellFixedPairs c).toFinset, (if q.1 = p.1 then avgN φ q.2 0 else 1) = avgN φ p.2 0 := by
      rw [← Finset.mul_prod_erase _ _ hp, ite_eq_left rfl]
      have hrest : ∏ q ∈ (cellFixedPairs c).toFinset.erase p, (if q.1 = p.1 then avgN φ q.2 0 else 1) = 1 :=
        Finset.prod_eq_one fun q hq => by
          have hqne : q ≠ p := (Finset.mem_erase.1 hq).1
          have hqmem : q ∈ cellFixedPairs c := List.mem_toFinset.1 (Finset.mem_erase.1 hq).2
          have hpmem : p ∈ cellFixedPairs c := List.mem_toFinset.1 hp
          have hfst_ne : q.1 ≠ p.1 := by
            intro heq
            have hnodup_all : (cellFixedPairs c).Nodup := List.Nodup.of_map Prod.fst hnd_fix
            -- Use `List.Nodup.of_map` / index uniqueness on `map Prod.fst`
            have hidx_eq : ∀ {L : List (Idx × ℕ)}, (L.map Prod.fst).Nodup →
                ∀ {a b}, a ∈ L → b ∈ L → a.1 = b.1 → a = b := by
              intro L
              induction L with
              | nil => intro _ _ _ h; simp at h
              | cons x xs ihL =>
                  intro hndL a b ha hb hab
                  obtain ⟨hnotx, hndxs⟩ := List.nodup_cons.1 hndL
                  rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
                  · rfl
                  · exfalso; exact hnotx (hab ▸ List.mem_map.2 ⟨b, hb', rfl⟩)
                  · exfalso; exact hnotx (hab.symm ▸ List.mem_map.2 ⟨a, ha', rfl⟩)
                  · exact ihL hndxs ha' hb' hab
            exact hqne (hidx_eq hnd_fix hqmem hpmem heq)
          simp [hfst_ne]
      rw [hrest, mul_one]
    rw [hfix_eq, hsm_eq1, mul_one]
  have hsm_val : ∀ l ∈ (cellSmIdxs c).toFinset,
      cellExpect μ c (fun d => φ (marksAt l d)) = smAvgK μ (smCut c) φ := fun l hl => by
    rw [hsingle l]
    have hnot_fix : l ∉ (cellFixedPairs c).map Prod.fst := fun hf =>
      hdisj l hf l (List.mem_toFinset.1 hl) rfl
    have hfix_eq1 : ∏ q ∈ (cellFixedPairs c).toFinset, (if q.1 = l then avgN φ q.2 0 else 1) = 1 :=
      Finset.prod_eq_one fun q hq => by
        have hne : q.1 ≠ l := fun heq => hnot_fix (heq ▸ List.mem_map.2 ⟨q, List.mem_toFinset.1 hq, rfl⟩)
        simp [hne]
    have hsm_eq : ∏ j ∈ (cellSmIdxs c).toFinset, (if j = l then smAvgK μ (smCut c) φ else 1) = smAvgK μ (smCut c) φ := by
      rw [Finset.prod_ite_eq', ite_eq_left hl]
    rw [hfix_eq1, hsm_eq, one_mul]
  -- Split `Finset.univ` into `((cellFixedPairs c).map Prod.fst).toFinset ∪ (cellSmIdxs c).toFinset`
  have huniv : Finset.univ = ((cellFixedPairs c).map Prod.fst).toFinset ∪ (cellSmIdxs c).toFinset := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, List.mem_toFinset, true_iff]
    rw [← List.mem_append, hsplit]; unfold allIdx; exact Finset.mem_toList.2 (Finset.mem_univ x)
  have hdisjF : Disjoint ((cellFixedPairs c).map Prod.fst).toFinset (cellSmIdxs c).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdisj x (List.mem_toFinset.1 hx1) x (List.mem_toFinset.1 hx2) rfl
  rw [huniv, Finset.sum_union hdisjF]
  have hsum_sm : ∑ l ∈ (cellSmIdxs c).toFinset, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2 =
      ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvgK μ (smCut c) φ ^ 2 := by
    rw [Finset.sum_congr rfl fun l hl => by rw [hsm_val l hl],
      Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hnd_sm]
    unfold cellSmIdxs cellSum; simp [allIdx_length]
  have hsum_fix : ∑ l ∈ ((cellFixedPairs c).map Prod.fst).toFinset, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2 =
      (n4Of c : ℝ≥0∞) * avgN φ 4 0 ^ 2 + (c.2.1 : ℝ≥0∞) * avgN φ 5 0 ^ 2 +
      (c.2.2.1 : ℝ≥0∞) * avgN φ 6 0 ^ 2 + (c.2.2.2.1 : ℝ≥0∞) * avgN φ 7 0 ^ 2 +
      (c.2.2.2.2 : ℝ≥0∞) * avgN φ 8 0 ^ 2 := by
    have htoF : ∑ l ∈ ((cellFixedPairs c).map Prod.fst).toFinset, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2 =
        (((cellFixedPairs c).map Prod.fst).map fun l => cellExpect μ c (fun d => φ (marksAt l d)) ^ 2).sum := by
      change ((((cellFixedPairs c).map Prod.fst).toFinset.val).map fun l => cellExpect μ c (fun d => φ (marksAt l d)) ^ 2).sum = _
      rw [List.toFinset_val, List.dedup_eq_self.2 hnd_fix]
      rfl
    rw [htoF, List.map_map]
    have hmap_eq : ((cellFixedPairs c).map ((fun l => cellExpect μ c (fun d => φ (marksAt l d)) ^ 2) ∘ Prod.fst)) =
        (cellFixedPairs c).map (fun p => avgN φ p.2 0 ^ 2) := by
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_def]
      rw [hpair_val p (List.mem_toFinset.2 hp)]
    rw [hmap_eq]
    unfold cellFixedPairs
    have hlen_a := allIdx_length
    unfold cellSum at hc
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_take, List.length_drop, hlen_a]
    have hm4 : min (n4Of c) (2 ^ subtreeHeight) = n4Of c := by omega
    have hm5 : min c.2.1 (2 ^ subtreeHeight - n4Of c) = c.2.1 := by omega
    have hm6 : min c.2.2.1 (2 ^ subtreeHeight - (n4Of c + c.2.1)) = c.2.2.1 := by omega
    have hm7 : min c.2.2.2.1 (2 ^ subtreeHeight - (n4Of c + c.2.1 + c.2.2.1)) = c.2.2.2.1 := by omega
    have hm8 : min c.2.2.2.2 (2 ^ subtreeHeight - (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)) = c.2.2.2.2 := by omega
    rw [hm4, hm5, hm6, hm7, hm8]
  rw [hsum_fix, hsum_sm]

/-- Jensen's inequality for `t ↦ 1 - (1 - t)^x` under any finite weighted average with weights summing to 1! -/
theorem one_sub_pow_jensen {β : Type} (s : Finset β) (w a : β → ℝ≥0∞)
    (hw : ∑ i ∈ s, w i = 1) (ha : ∀ i ∈ s, a i ≤ 1) (x : ℕ) :
    ∑ i ∈ s, w i * (1 - (1 - a i) ^ x) ≤ 1 - (1 - ∑ i ∈ s, w i * a i) ^ x := by
  have hsum_a_le1 : ∑ i ∈ s, w i * a i ≤ 1 := by
    calc ∑ i ∈ s, w i * a i ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum fun i hi => mul_le_mul_right (ha i hi) _
      _ = 1 := by simp [hw]
  have hw_nt : ∀ i ∈ s, w i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (fun _ _ => bot_le) hi).trans hw.le)
  have ha_nt : ∀ i ∈ s, a i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top ENNReal.one_ne_top (ha i hi)
  have hconv : (1 - ∑ i ∈ s, w i * a i) ^ x ≤ ∑ i ∈ s, w i * (1 - a i) ^ x := by
    have hwR : ∑ i ∈ s, (w i).toReal = 1 := by
      rw [← ENNReal.toReal_sum hw_nt, hw, ENNReal.toReal_one]
    have hjen := (convexOn_pow x).map_sum_le (t := s) (w := fun i => (w i).toReal)
      (p := fun i => 1 - (a i).toReal) (fun _ _ => ENNReal.toReal_nonneg) hwR
      (fun i hi => sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha i hi)))
    simp only [smul_eq_mul] at hjen
    have hsum1a : ∑ i ∈ s, (w i).toReal * (1 - (a i).toReal) = 1 - ∑ i ∈ s, (w i).toReal * (a i).toReal := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwR]
    rw [hsum1a] at hjen
    have hLHS : 1 - ∑ i ∈ s, w i * a i = ENNReal.ofReal (1 - ∑ i ∈ s, (w i).toReal * (a i).toReal) := by
      rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw_nt i hi), ENNReal.ofReal_toReal (ha_nt i hi)]
    have hRHS : ∑ i ∈ s, w i * (1 - a i) ^ x = ENNReal.ofReal (∑ i ∈ s, (w i).toReal * (1 - (a i).toReal) ^ x) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg ENNReal.toReal_nonneg
        (pow_nonneg (sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha i hi))) x))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw_nt i hi),
        ENNReal.ofReal_pow (sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha i hi))),
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal (ha_nt i hi)]
    rw [hLHS, hRHS, ← ENNReal.ofReal_pow (by
      have := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_a_le1)
      rw [ENNReal.toReal_sum (fun i hi => ENNReal.mul_ne_top (hw_nt i hi) (ha_nt i hi))] at this
      simp_rw [ENNReal.toReal_mul] at this; linarith)]
    exact ENNReal.ofReal_le_ofReal hjen
  have h1 : (∑ i ∈ s, w i * (1 - (1 - a i) ^ x)) + ∑ i ∈ s, w i * (1 - a i) ^ x = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ s, (w i * (1 - (1 - a i) ^ x) + w i * (1 - a i) ^ x)
        = ∑ i ∈ s, w i * ((1 - (1 - a i) ^ x) + (1 - a i) ^ x) :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i _ => by
            rw [tsub_add_cancel_of_le (pow_le_one' tsub_le_self x)]
      _ = 1 := by simp [hw]
  have hnt : ∑ i ∈ s, w i * (1 - a i) ^ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((le_add_self).trans h1.le)
  have heq : ∑ i ∈ s, w i * (1 - (1 - a i) ^ x) = 1 - ∑ i ∈ s, w i * (1 - a i) ^ x :=
    ENNReal.eq_sub_of_add_eq hnt h1
  rw [heq]; exact tsub_le_tsub_left hconv 1

/-- Jensen's inequality for `1 - (1 - h d)^x` under `cellExpect μ c`! -/
theorem cellExpect_jensen_one_sub_pow (μ : ℝ≥0) (c : Cell) {h : Multiset View → ℝ≥0∞}
    (hh : ∀ d, h d ≤ 1) (x : ℕ) :
    cellExpect μ c (fun d => 1 - (1 - h d) ^ x) ≤ 1 - (1 - cellExpect μ c h) ^ x := by
  have havgN : ∀ {U : Type} [Fintype U] [Nonempty U] (g : Multiset U → ℝ≥0∞), (∀ X, g X ≤ 1) →
      ∀ n X, avgN (fun Y => 1 - (1 - g Y) ^ x) n X ≤ 1 - (1 - avgN g n X) ^ x := by
    intro U _ _ g hg n
    induction n with
    | zero => intro X; exact le_rfl
    | succ n ih =>
        intro X
        simp only [avgN]
        have hstep := freshAvg_mono (Finset.univ : Finset U) fun u _ => ih (X + {u})
        refine hstep.trans ?_
        unfold freshAvg
        have hw1 : ∑ _u : U, ((Finset.univ : Finset U).card : ℝ≥0∞)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel (by exact_mod_cast Finset.univ_nonempty.card_pos.ne')
            (ENNReal.natCast_ne_top _)]
        have hj := one_sub_pow_jensen (Finset.univ : Finset U) (fun _ => ((Finset.univ : Finset U).card : ℝ≥0∞)⁻¹)
          (fun u => avgN g n (X + {u})) hw1
          (fun u _ => (avgN_mono hg n _).trans (le_of_eq (avgN_const 1 n _))) x
        simpa only [Finset.mul_sum] using hj
  have hsm : ∀ (ls : List Idx) (d : Multiset View),
      avgListSmK μ (smCut c) (fun e => 1 - (1 - h e) ^ x) ls d ≤ 1 - (1 - avgListSmK μ (smCut c) h ls d) ^ x := by
    intro ls
    induction ls with
    | nil => intro d; exact le_rfl
    | cons l ls ih =>
        intro d
        simp only [avgListSmK]
        have h1 : ∑ n ∈ Finset.range (smCut c), pCondK μ (smCut c) n * avgN (fun Xs => avgListSmK μ (smCut c) (fun e => 1 - (1 - h e) ^ x) ls (d + Xs.map (l, ·))) n 0 ≤
            ∑ n ∈ Finset.range (smCut c), pCondK μ (smCut c) n * (1 - (1 - avgN (fun Xs => avgListSmK μ (smCut c) h ls (d + Xs.map (l, ·))) n 0) ^ x) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_right
            ((avgN_mono (fun Xs => ih _) n 0).trans (havgN (fun Xs => avgListSmK μ (smCut c) h ls (d + Xs.map (l, ·)))
              (fun Xs => (avgListSmK_mono μ (smCut c) hh ls _).trans (le_of_eq (avgListSmK_const μ (smCut_pos c) 1 ls _))) n 0)) _
        refine h1.trans (one_sub_pow_jensen (Finset.range (smCut c)) (pCondK μ (smCut c)) _ (sum_pCondK μ (smCut_pos c)) (fun n _ => ?_) x)
        exact (avgN_mono (fun Xs => (avgListSmK_mono μ (smCut c) hh ls _).trans (le_of_eq (avgListSmK_const μ (smCut_pos c) 1 ls _))) n 0).trans
          (le_of_eq (avgN_const 1 n 0))
  have hfix : ∀ (ps : List (Idx × ℕ)) (g : Multiset View → ℝ≥0∞), (∀ e, g e ≤ 1) →
      ∀ d, avgListFixed (fun e => 1 - (1 - g e) ^ x) ps d ≤ 1 - (1 - avgListFixed g ps d) ^ x := by
    intro ps
    induction ps with
    | nil => intro _ _ _; exact le_rfl
    | cons p ps ih =>
        intro g hg d
        rcases p with ⟨l, n⟩
        simp only [avgListFixed]
        exact (avgN_mono (fun Xs => ih g hg _) n 0).trans (havgN _
          (fun Xs => (avgListFixed_mono hg ps _).trans (le_of_eq (avgListFixed_const 1 ps _))) n 0)
  unfold cellExpect
  exact (avgListFixed_mono (fun d => hsm (cellSmIdxs c) d) _ 0).trans
    (hfix (cellFixedPairs c) (fun d => avgListSmK μ (smCut c) h (cellSmIdxs c) d)
      (fun d => (avgListSmK_mono μ (smCut c) hh _ d).trans (le_of_eq (avgListSmK_const μ (smCut_pos c) 1 _ d))) 0)

end CellDecomp

/-! ### Section 2: Closed-form exponential and 3-line linear lower bounds on `bellmanDelta` -/

section BellmanLowerBounds

variable [Params]

theorem budget_zero_lt_pow_of_lt {r : ℕ} (hr : 1 ≤ r) (hrx : (r : ℝ) < spaceReal)
    {P : ℝ≥0∞} (hP : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal)) :
    budget 0 r < (1 - P) ^ r := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp1 : (1 : ℝ) < spaceReal := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1s : (0 : ℝ) < 1 - 1 / spaceReal := by rw [sub_pos, div_lt_one hsp]; exact hsp1
  have hbern : 1 - (r : ℝ) / spaceReal ≤ (1 - 1 / spaceReal) ^ r := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / spaceReal) by
      have : 1 / spaceReal ≤ 1 := (div_le_one hsp).2 hsp1.le; linarith) r
    simpa [sub_eq_add_neg, div_eq_mul_inv, mul_comm] using h
  have hP_lt_real : P.toReal < (2 - 1 / spaceReal) / spaceReal := by
    have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP.trans ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_toReal hP_nt] at hP
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      have : 1 / spaceReal < 1 := (div_lt_one hsp).2 hsp1
      exact div_pos (by linarith) hsp)).1 hP
  have hP1 : P < 1 := lt_of_lt_of_le hP (by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one hsp]; unfold spaceReal
    have : (2 : ℝ) ≤ (2 : ℝ) ^ digestBits := by
      have h2 : 2 ≤ 2 ^ digestBits := by rw [digestBits_eq]; norm_num
      exact_mod_cast h2
    have hpos_inv : 0 ≤ 1 / ((2 : ℝ) ^ digestBits) := by positivity
    linarith)
  have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP1.trans ENNReal.one_lt_top)
  have h1P : (1 : ℝ≥0∞) - P = ENNReal.ofReal (1 - P.toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hP_nt]
  have h1P_pos : 0 < 1 - P.toReal := by
    have hP1' : P < ENNReal.ofReal 1 := by simpa using hP1
    have := ENNReal.toReal_lt_of_lt_ofReal hP1'
    linarith
  have hsq_lt : (1 - 1 / spaceReal) ^ 2 < 1 - P.toReal := by
    have heq : (1 - 1 / spaceReal) ^ 2 = 1 - (2 - 1 / spaceReal) / spaceReal := by field_simp [hsp.ne']; ring
    linarith
  have hbud : budget 0 r ≤ ENNReal.ofReal (((1 - 1 / spaceReal) ^ 2) ^ r) := by
    unfold budget
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_zero, sub_zero, show (spaceReal - r) / spaceReal = 1 - (r : ℝ) / spaceReal by field_simp [hsp.ne']]
    calc (1 - (r : ℝ) / spaceReal) * (1 - 1 / spaceReal) ^ r
        ≤ (1 - 1 / spaceReal) ^ r * (1 - 1 / spaceReal) ^ r :=
          mul_le_mul_of_nonneg_right hbern (pow_nonneg h1s.le r)
      _ = ((1 - 1 / spaceReal) ^ 2) ^ r := by rw [← mul_pow, sq]
  refine lt_of_le_of_lt hbud ?_
  rw [h1P, ← ENNReal.ofReal_pow h1P_pos.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos h1P_pos r)).2
    (pow_lt_pow_left₀ hsq_lt (sq_nonneg _) (by omega))

theorem digestSurplus_ge_linear {x r : ℕ} (hr : 1 ≤ r) (hrx : r < x) (hx : (x : ℝ) < spaceReal)
    {B_min P : ℝ≥0∞} (hB_le : B_min ≤ budget 0 x)
    (hP : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal)) :
    B_min * (2 * ν - P) ≤ digestSurplus r P := by
  have hr_lt : (r : ℝ) < spaceReal := lt_of_lt_of_le (by exact_mod_cast hrx) hx.le
  have hlt := budget_zero_lt_pow_of_lt hr hr_lt hP
  unfold digestSurplus
  rw [ite_eq_right (not_le.2 hlt)]
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp1 : (1 : ℝ) < spaceReal := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by rw [sub_nonneg, div_le_one hsp]; exact hsp1.le
  have hbr_ge_bx : budget 0 x ≤ budget 0 r := by
    have hstep : ∀ a b : ℕ, a ≤ b → (b : ℝ) < spaceReal → budget 0 b ≤ budget 0 a := by
      intro a b hab hb
      induction hab with
      | refl => exact le_rfl
      | @step k hle ih =>
          have hk1 : ((0 : ℕ) + k + 1 : ℝ) ≤ spaceReal := by
            simp only [Nat.cast_zero, zero_add]; exact_mod_cast hb.le
          exact (budget_succ_le 0 k hk1).trans (ih (by push_cast at hb; linarith))
    exact hstep r x (Nat.le_of_lt hrx) hx
  have hB_le_r : B_min ≤ budget 0 r := hB_le.trans hbr_ge_bx
  have hbr_nt : budget 0 r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (budget_le_one 0 r (by simpa using hr_lt))
  have hP1 : P ≤ 1 := le_of_lt (lt_of_lt_of_le hP (by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one hsp]; unfold spaceReal
    have h2 : 2 ≤ 2 ^ digestBits := by rw [digestBits_eq]; norm_num
    have : (2 : ℝ) ≤ (2 : ℝ) ^ digestBits := by exact_mod_cast h2
    have hinv : 0 ≤ 1 / ((2 : ℝ) ^ digestBits) := by positivity
    linarith))
  have hP_nt : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
  -- Show `budget 0 r * (2 * ν) ≤ budget 0 r - budget 0 (r + 1)`
  have hdiff : budget 0 r * (2 * ν) + budget 0 (r + 1) ≤ budget 0 r := by
    have h2nu : (2 : ℝ≥0∞) * ν = ENNReal.ofReal (2 / spaceReal) := by
      rw [nu_eq_one_div_space, mul_one_div, ENNReal.ofReal_div_of_pos hsp, ENNReal.ofReal_ofNat]
      congr 1; unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2nu]; unfold budget
    have hr1_lt : ((r + 1 : ℕ) : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hrx) hx
    have hnn1 : 0 ≤ (spaceReal - (0 : ℕ) - r) / (spaceReal - (0 : ℕ)) * (1 - 1 / spaceReal) ^ r := by
      rw [Nat.cast_zero, sub_zero]; exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s r)
    have hnn2 : 0 ≤ (spaceReal - (0 : ℕ) - (r + 1 : ℕ)) / (spaceReal - (0 : ℕ)) * (1 - 1 / spaceReal) ^ (r + 1) := by
      rw [Nat.cast_zero, sub_zero]; exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s (r + 1))
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_add (mul_nonneg hnn1 (by positivity)) hnn2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_zero, sub_zero, pow_succ]
    have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hident : (spaceReal - r) / spaceReal * (1 - 1 / spaceReal) ^ r -
        ((spaceReal - r) / spaceReal * (1 - 1 / spaceReal) ^ r * (2 / spaceReal) +
         (spaceReal - (r + 1 : ℕ)) / spaceReal * ((1 - 1 / spaceReal) ^ r * (1 - 1 / spaceReal))) =
        (1 - 1 / spaceReal) ^ r * ((r : ℝ) - 1) / spaceReal ^ 2 := by
      push_cast; field_simp [hsp.ne']; ring
    have hpos_rhs : 0 ≤ (1 - 1 / spaceReal) ^ r * ((r : ℝ) - 1) / spaceReal ^ 2 :=
      div_nonneg (mul_nonneg (pow_nonneg h1s r) (by linarith)) (sq_nonneg _)
    linarith
  have h1 : budget 0 r * (2 * ν - P) ≤ (1 - P) * budget 0 r - budget 0 (r + 1) := by
    by_cases h2P : 2 * ν ≤ P
    · rw [tsub_eq_zero_of_le h2P, mul_zero]; exact bot_le
    · have hPle : P ≤ 2 * ν := le_of_not_ge h2P
      have hbrP_nt : budget 0 r * P ≠ ⊤ := ENNReal.mul_ne_top hbr_nt hP_nt
      have h1P_eq : (1 - P) * budget 0 r + budget 0 r * P = budget 0 r := by
        calc (1 - P) * budget 0 r + budget 0 r * P = ((1 - P) + P) * budget 0 r := by ring
          _ = budget 0 r := by rw [tsub_add_cancel_of_le hP1, one_mul]
      have hbr1_nt : budget 0 (r + 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
        (budget_le_one 0 (r + 1) (by
          have hr1_lt : ((r + 1 : ℕ) : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hrx) hx
          simpa using hr1_lt))
      refine ENNReal.le_sub_of_add_le_right hbr1_nt ?_
      rw [← ENNReal.add_le_add_iff_right hbrP_nt, h1P_eq]
      calc budget 0 r * (2 * ν - P) + budget 0 (r + 1) + budget 0 r * P
          = budget 0 r * ((2 * ν - P) + P) + budget 0 (r + 1) := by ring
        _ = budget 0 r * (2 * ν) + budget 0 (r + 1) := by rw [tsub_add_cancel_of_le hPle]
        _ ≤ budget 0 r := hdiff
  exact (mul_le_mul_left hB_le_r _).trans h1

/-- Exact 12-line exponential lower bound on `bellmanDelta` (starting at `r = 1` where `digestSurplus` turns on):
if `M0 ≤ deltaCap B_min`, `r_eff * B_min ≤ s_cap`, `r_eff ≤ 1`,
`P < (2 - 1/spaceReal)/spaceReal`, `P + r_eff * ν ≤ 2 * ν`,
and `(B_min + M0) * P + M0 * C ≤ B_min * (2 * ν)`, then for all `1 ≤ r ≤ x`:
`M0 * (1 - (1 - (r_eff * B_min * ν) / M0)^(r - 1)) ≤ bellmanDelta s_cap B_min r P C`. -/
theorem bellmanDelta_ge_exp {x : ℕ} {s_cap B_min P C M0 r_eff : ℝ≥0∞}
    (hx : (x : ℝ) < spaceReal)
    (hB_le : B_min ≤ budget 0 x)
    (hM0_pos : 0 < M0) (hM0_nt : M0 ≠ ⊤)
    (hM0_cap : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M0 ≤ B_min)
    (hr_cap : r_eff * B_min ≤ s_cap) (hr1 : r_eff ≤ 1)
    (hP_lt : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal))
    (hP_le : P + r_eff * ν ≤ 2 * ν)
    (hZ_le : (B_min + M0) * P + M0 * C ≤ B_min * (2 * ν))
    (hPC1 : P + C ≤ 1)
    (hα1 : (r_eff * B_min * ν) / M0 ≤ 1) :
    ∀ r, 1 ≤ r → r ≤ x →
      M0 * (1 - (1 - (r_eff * B_min * ν) / M0) ^ (r - 1)) ≤ bellmanDelta s_cap B_min r P C := by
  set α := (r_eff * B_min * ν) / M0 with hα
  have hMα : M0 * α = r_eff * B_min * ν := by
    rw [hα, ENNReal.mul_div_cancel hM0_pos.ne' hM0_nt]
  have hMα_le_s : M0 * α ≤ s_cap * ν := by rw [hMα]; exact mul_le_mul_left hr_cap ν
  have hMα_le_B : M0 * α ≤ B_min * ν := by
    rw [hMα]; exact mul_le_mul_left (mul_le_of_le_one_left' hr1) ν
  have hP_le_2nu : P ≤ 2 * ν := le_self_add.trans hP_le
  have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP_lt.trans ENNReal.ofReal_lt_top)
  have hMα_le_S : M0 * α ≤ B_min * (2 * ν - P) := by
    rw [hMα]
    have hr_le : r_eff * ν ≤ 2 * ν - P := ENNReal.le_sub_of_add_le_left hP_nt hP_le
    calc r_eff * B_min * ν = B_min * (r_eff * ν) := by ring
      _ ≤ B_min * (2 * ν - P) := mul_le_mul_right hr_le _
  have hPC_M0 : (P + C) * M0 ≤ B_min * (2 * ν - P) := by
    have hB_nt : B_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hB_le.trans (budget_le_one 0 x (by simpa using hx)))
    rw [ENNReal.mul_sub (fun _ _ => hB_nt)]
    refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top hB_nt hP_nt) ?_
    calc (P + C) * M0 + B_min * P = (B_min + M0) * P + M0 * C := by ring
      _ ≤ B_min * (2 * ν) := hZ_le
  -- Key 4-line linear recurrence helper: if `M0 * α ≤ A` and `q * M0 ≤ A` (with `q ≤ 1`),
  -- then `g (k + 1) ≤ A + (1 - q) * g k` where `g k = M0 * (1 - (1 - α)^k)`!
  have hrec : ∀ (A q : ℝ≥0∞) (hq : q ≤ 1) (k : ℕ),
      M0 * α ≤ A → q * M0 ≤ A →
      M0 * (1 - (1 - α) ^ (k + 1)) ≤ A + (1 - q) * (M0 * (1 - (1 - α) ^ k)) := by
    intro A q hq k hA1 hA2
    set u := (1 - α) ^ k with hu
    have hu1 : u ≤ 1 := pow_le_one' tsub_le_self k
    have hu_nt : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu1
    have hstep_g : 1 - (1 - α) ^ (k + 1) = (1 - u) + α * u := by
      rw [pow_succ', ← hu]
      exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self hu1)) (by
        calc (1 - u) + α * u + (1 - α) * u = (1 - u) + (α + (1 - α)) * u := by ring
          _ = (1 - u) + u := by rw [add_tsub_cancel_of_le hα1, one_mul]
          _ = 1 := tsub_add_cancel_of_le hu1)).symm
    calc M0 * (1 - (1 - α) ^ (k + 1))
        = M0 * (1 - u) + (M0 * α) * u := by rw [hstep_g, mul_add]; ring
      _ = ((1 - q) + q) * (M0 * (1 - u)) + (M0 * α) * u := by rw [tsub_add_cancel_of_le hq, one_mul]
      _ = (q * M0) * (1 - u) + (M0 * α) * u + (1 - q) * (M0 * (1 - u)) := by ring
      _ ≤ A * (1 - u) + A * u + (1 - q) * (M0 * (1 - u)) :=
          add_le_add (add_le_add (mul_le_mul_left hA2 _) (mul_le_mul_left hA1 _)) le_rfl
      _ = A * ((1 - u) + u) + (1 - q) * (M0 * (1 - u)) := by ring
      _ = A + (1 - q) * (M0 * (1 - u)) := by rw [tsub_add_cancel_of_le hu1, mul_one]
  intro r hr1' hrx
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simp [bellmanDelta]
      · have hr_ge1 : 1 ≤ r := by omega
        have hih := ih hr_ge1 (by omega)
        have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [hsub]
        simp only [bellmanDelta]
        refine le_min ?_ (le_min ?_ ?_)
        · -- Branch 1 (cap): `g(k+1) ≤ g(k) + M0*α ≤ prev + s_cap*ν`
          have h1 := hrec (s_cap * ν) 0 bot_le (r - 1) hMα_le_s (by simp)
          simp only [tsub_zero, one_mul] at h1
          exact h1.trans (by rw [add_comm]; exact add_le_add hih le_rfl)
        · -- Branch 2 (WOTS): `g(k+1) ≤ B_min*ν + (1 - 1561*ν)*g(k)`
          have h2 := hrec (B_min * ν) (((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν)
            neighborBound_succ_mul_nu_le_one (r - 1) hMα_le_B
            (by calc ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν * M0 = ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M0 * ν := by ring
                  _ ≤ B_min * ν := mul_le_mul_left hM0_cap ν)
          exact h2.trans (add_le_add le_rfl (mul_le_mul_right hih _))
        · -- Branch 3 (digest): `g(k+1) ≤ digestSurplus r P + (1 - (P+C))*g(k)`
          have hS := digestSurplus_ge_linear hr_ge1 (by omega : r < x) hx hB_le hP_lt
          have h3 := hrec (B_min * (2 * ν - P)) (P + C) hPC1 (r - 1) hMα_le_S hPC_M0
          exact h3.trans (add_le_add hS (mul_le_mul_right hih _))

end BellmanLowerBounds

/-! ### Section 3: Exact Poisson Cell Decomposition (`poisIID_cell_decomp`, `poisIID_sum_marks`) -/

section PoisCellDecomp

attribute [local instance] Classical.propDecidable

variable [Params]

/-- Index-symmetry of a view functional: invariant under relabeling subtree indices by a permutation. -/
def IndexSymm (f : Multiset View → ℝ≥0∞) : Prop :=
  ∀ (σ : Equiv.Perm Idx) (d : Multiset View), f (d.map fun v => (σ v.1, v.2)) = f d

theorem marksAt_map_perm (σ : Equiv.Perm Idx) (l : Idx) (d : Multiset View) :
    marksAt l (d.map fun v => (σ v.1, v.2)) = marksAt (σ.symm l) d := by
  induction d using Multiset.induction_on with
  | empty => simp [marksAt]
  | cons v d ih =>
      unfold marksAt at ih ⊢
      simp only [Multiset.map_cons, Multiset.filter_cons]
      by_cases h : σ v.1 = l
      · have h' : v.1 = σ.symm l := by rw [← h, Equiv.symm_apply_apply]
        simp [h, h', ih]
      · have h' : v.1 ≠ σ.symm l := fun he => h (by rw [he, Equiv.apply_symm_apply])
        simp [h, h', ih]

theorem price_indexSymm : IndexSymm price := by
  intro σ d
  rw [price_decomp, price_decomp]
  simp_rw [marksAt_map_perm]
  exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl

theorem priceNear_indexSymm : IndexSymm priceNear := by
  intro σ d
  unfold priceNear
  rw [priceNearU_decomp, priceNearU_decomp]
  simp_rw [marksAt_map_perm]
  exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl

theorem indexSymm_of_price_pair (F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) :
    IndexSymm (fun d => F (price d) (priceNear d)) := fun σ d => by
  dsimp only; rw [price_indexSymm σ d, priceNear_indexSymm σ d]

theorem indexSymm_const (c : ℝ≥0∞) : IndexSymm (fun _ => c) := fun _ _ => rfl

theorem avgL_map_perm (f : Multiset View → ℝ≥0∞) (σ : Equiv.Perm Idx) :
    ∀ (L : List Idx) (d : Multiset View),
      avgL (fun e => f (e.map fun v => (σ v.1, v.2))) L d =
        avgL f (L.map σ) (d.map fun v => (σ v.1, v.2))
  | [], _ => rfl
  | l :: L, d => by
      simp only [List.map_cons, avgL]
      congr 1; funext m
      have h := avgL_map_perm f σ L (d + {(l, m)})
      simpa [Multiset.map_add, Multiset.map_singleton] using h

theorem avgMs_map_perm {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f) (σ : Equiv.Perm Idx)
    (e : Multiset Idx) : avgMs f (e.map σ) = avgMs f e := by
  induction e using Quot.inductionOn with
  | _ L =>
      change avgL f (L.map σ) 0 = avgL f L 0
      have h := avgL_map_perm f σ L 0
      simp only [Multiset.map_zero] at h
      rw [← h]
      have hfn : (fun e : Multiset View => f (e.map fun v => (σ v.1, v.2))) = f :=
        funext (hf σ)
      rw [hfn]

theorem count_msOfList_nodup {ι : Type} [DecidableEq ι] (k : ι → ℕ) :
    ∀ (ls : List ι), ls.Nodup → ∀ l, Multiset.count l (msOfList ls k) = if l ∈ ls then k l else 0
  | [], _, _ => by simp [msOfList]
  | a :: ls, hnd, l => by
      have ha_not : a ∉ ls := (List.nodup_cons.1 hnd).1
      have hls_nd : ls.Nodup := (List.nodup_cons.1 hnd).2
      simp only [msOfList, Multiset.count_add, Multiset.count_replicate,
        count_msOfList_nodup k ls hls_nd l, List.mem_cons]
      by_cases hla : l = a
      · subst hla; simp [ha_not]
      · have hne : a ≠ l := Ne.symm hla
        simp [hla, hne]

theorem msOf_comp_perm (σ : Equiv.Perm Idx) (k : Idx → ℕ) :
    msOf (k ∘ σ) = (msOf k).map σ.symm := by
  ext l
  have hnd : (Finset.univ : Finset Idx).toList.Nodup := Finset.nodup_toList _
  unfold msOf
  rw [count_msOfList_nodup (k ∘ σ) _ hnd l, ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ l))]
  rw [Multiset.count_map]
  have hfilt : (msOfList (Finset.univ : Finset Idx).toList k).filter (fun a => l = σ.symm a) =
      (msOfList (Finset.univ : Finset Idx).toList k).filter (fun a => σ l = a) := by
    congr 1; funext a; exact propext ⟨fun h => by rw [h, Equiv.apply_symm_apply], fun h => by rw [← h, Equiv.symm_apply_apply]⟩
  rw [hfilt, ← Multiset.count_eq_card_filter_eq, count_msOfList_nodup k _ hnd (σ l),
    ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ (σ l)))]
  rfl

theorem avgK_perm {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f) (σ : Equiv.Perm Idx) (k : Idx → ℕ) :
    avgK f (k ∘ σ) = avgK f k := by
  unfold avgK
  rw [msOf_comp_perm, avgMs_map_perm hf]

theorem poisList_append {ι : Type} [DecidableEq ι] (a : ℝ≥0) :
    ∀ (A B : List ι) (G : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ),
      poisList a (A ++ B) G k = poisList a B (poisList a A G) k
  | [], _, _, _ => rfl
  | x :: A, B, G, k => by
      simp only [List.cons_append, poisList]
      exact poisList_append a A B (pois a x G) k

theorem poisList_comp_perm (μ : ℝ≥0) (σ : Equiv.Perm Idx) :
    ∀ (ls : List Idx) (G : (Idx → ℕ) → ℝ≥0∞) (k : Idx → ℕ),
      poisList μ ls (fun x => G (x ∘ σ)) k = poisList μ (ls.map σ.symm) G (k ∘ σ)
  | [], _, _ => rfl
  | l :: ls, G, k => by
      simp only [List.map_cons, poisList]
      have h1 : pois μ l (fun x => G (x ∘ σ)) = fun x => pois μ (σ.symm l) G (x ∘ σ) := by
        funext x; unfold pois
        refine tsum_congr fun n => ?_
        dsimp only; congr 2; funext j
        simp only [Function.comp_apply, Pi.add_apply]
        by_cases hj : σ j = l
        · have hj' : j = σ.symm l := by rw [← hj, Equiv.symm_apply_apply]
          rw [hj, hj', Pi.single_eq_same, Pi.single_eq_same]
        · have hj' : j ≠ σ.symm l := fun h => hj (by rw [h, Equiv.apply_symm_apply])
          rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']
      rw [h1]
      exact poisList_comp_perm μ σ ls (pois μ (σ.symm l) G) k

theorem poisIID_comp_perm (μ : ℝ≥0) (σ : Equiv.Perm Idx) (G : (Idx → ℕ) → ℝ≥0∞) :
    poisIID μ (fun k => G (k ∘ σ)) 0 = poisIID μ G 0 := by
  unfold poisIID
  rw [poisList_comp_perm μ σ]
  have hperm : ((Finset.univ : Finset Idx).toList.map σ.symm).Perm (Finset.univ : Finset Idx).toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map σ.symm.injective) (Finset.nodup_toList _)).2 ?_
    intro l; simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ l, Equiv.symm_apply_apply σ l⟩
  rw [poisList_perm μ hperm G]
  rfl

theorem poisList_add {ι : Type} [DecidableEq ι] (a : ℝ≥0) :
    ∀ (ls : List ι) (F G : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ),
      poisList a ls (fun x => F x + G x) k = poisList a ls F k + poisList a ls G k
  | [], _, _, _ => rfl
  | l :: ls, F, G, k => by
      simp only [poisList]
      have h1 : pois a l (fun x => F x + G x) = fun x => pois a l F x + pois a l G x := by
        funext x; unfold pois; simp_rw [mul_add]; exact tsum_add
      rw [h1, poisList_add a ls]

theorem poisList_const_mul {ι : Type} [DecidableEq ι] (a : ℝ≥0) (c : ℝ≥0∞) :
    ∀ (ls : List ι) (F : (ι → ℕ) → ℝ≥0∞) (k : ι → ℕ),
      poisList a ls (fun x => c * F x) k = c * poisList a ls F k
  | [], _, _ => rfl
  | l :: ls, F, k => by
      simp only [poisList]
      have h1 : pois a l (fun x => c * F x) = fun x => c * pois a l F x := by
        funext x; unfold pois; rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => by ring
      rw [h1, poisList_const_mul a c ls]

theorem poisList_const {ι : Type} [DecidableEq ι] (a : ℝ≥0) (c : ℝ≥0∞) :
    ∀ (ls : List ι) (k : ι → ℕ), poisList a ls (fun _ => c) k = c
  | [], _ => rfl
  | l :: ls, k => by
      simp only [poisList]
      have h1 : pois a l (fun _ => c) = fun _ => c := by
        funext x; unfold pois; rw [ENNReal.tsum_mul_right, poisW_tsum, one_mul]
      rw [h1, poisList_const a c ls]

theorem poisList_mono {ι : Type} [DecidableEq ι] (a : ℝ≥0) {F G : (ι → ℕ) → ℝ≥0∞}
    (h : ∀ x, F x ≤ G x) :
    ∀ (ls : List ι) (k : ι → ℕ), poisList a ls F k ≤ poisList a ls G k
  | [], k => h k
  | _l :: ls, k => poisList_mono a (fun _ => tsum_le_tsum fun _ => mul_le_mul_right (h _) _) ls k

theorem poisIID_finset_sum {β : Type} (μ : ℝ≥0) (s : Finset β) (F : β → (Idx → ℕ) → ℝ≥0∞) :
    poisIID μ (fun k => ∑ b ∈ s, F b k) 0 = ∑ b ∈ s, poisIID μ (F b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 _ 0
  | insert b s hb ih =>
      have h1 : (fun k => ∑ b' ∈ insert b s, F b' k) = fun k => F b k + ∑ b' ∈ s, F b' k :=
        funext fun k => Finset.sum_insert hb
      rw [h1]; unfold poisIID at ih ⊢; rw [poisList_add, ih, Finset.sum_insert hb]

/-- Predicate that count vector `k` places its `4, 5, 6, 7, 8` indices on `S4, S6, S7, S8, S9`
and all other indices have count `< K`. -/
def isFixedCell (K : ℕ) (S4 S6 S7 S8 S9 : Finset Idx) (k : Idx → ℕ) : Prop :=
  (∀ l ∈ S4, k l = 4) ∧ (∀ l ∈ S6, k l = 5) ∧ (∀ l ∈ S7, k l = 6) ∧ (∀ l ∈ S8, k l = 7) ∧ (∀ l ∈ S9, k l = 8) ∧
  (∀ l, l ∉ S4 → l ∉ S6 → l ∉ S7 → l ∉ S8 → l ∉ S9 → k l < K)

/-- The finite set of all disjoint `(S4, S6, S7, S8, S9)` placements for cell `c`. -/
noncomputable def cellTuples (c : Cell) :
    Finset (Finset Idx × Finset Idx × Finset Idx × Finset Idx × Finset Idx) :=
  ((Finset.univ : Finset Idx).powersetCard (n4Of c)).biUnion fun S4 =>
    (((Finset.univ : Finset Idx) \ S4).powersetCard c.2.1).biUnion fun S6 =>
      ((((Finset.univ : Finset Idx) \ S4) \ S6).powersetCard c.2.2.1).biUnion fun S7 =>
        (((((Finset.univ : Finset Idx) \ S4) \ S6) \ S7).powersetCard c.2.2.2.1).biUnion fun S8 =>
          ((((((Finset.univ : Finset Idx) \ S4) \ S6) \ S7) \ S8).powersetCard c.2.2.2.2).map
            ⟨fun S9 => (S4, S6, S7, S8, S9),
              fun _ _ h => by injection h with _ h; injection h with _ h; injection h with _ h; injection h⟩

theorem card_cellTuples (c : Cell) : (cellTuples c).card = cellCount (2 ^ subtreeHeight) c := by
  unfold cellTuples cellCount
  have hM : (Finset.univ : Finset Idx).card = 2 ^ subtreeHeight := by simp [Idx]
  rw [Finset.card_biUnion]
  · calc ∑ S4 ∈ Finset.powersetCard (n4Of c) (Finset.univ : Finset Idx),
          ((((Finset.univ : Finset Idx) \ S4).powersetCard c.2.1).biUnion fun S6 =>
            ((((Finset.univ : Finset Idx) \ S4) \ S6).powersetCard c.2.2.1).biUnion fun S7 =>
              (((((Finset.univ : Finset Idx) \ S4) \ S6) \ S7).powersetCard c.2.2.2.1).biUnion fun S8 =>
                ((((((Finset.univ : Finset Idx) \ S4) \ S6) \ S7) \ S8).powersetCard c.2.2.2.2).map
                  ⟨fun S9 => (S4, S6, S7, S8, S9), _⟩).card
        = ∑ _S4 ∈ Finset.powersetCard (n4Of c) (Finset.univ : Finset Idx),
            Nat.choose (2 ^ subtreeHeight - n4Of c) c.2.1 *
              Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1) c.2.2.1 *
              Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1) c.2.2.2.1 *
              Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1 - c.2.2.2.1) c.2.2.2.2 := by
          refine Finset.sum_congr rfl fun S4 hS4 => ?_
          have hcard4 : S4.card = n4Of c := (Finset.mem_powersetCard.1 hS4).2
          have hc4 : ((Finset.univ : Finset Idx) \ S4).card = 2 ^ subtreeHeight - n4Of c := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), hM, hcard4]
          rw [Finset.card_biUnion]
          · calc _ = ∑ _S6 ∈ ((Finset.univ : Finset Idx) \ S4).powersetCard c.2.1,
                  Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1) c.2.2.1 *
                    Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1) c.2.2.2.1 *
                    Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1 - c.2.2.2.1) c.2.2.2.2 := by
                  refine Finset.sum_congr rfl fun S6 hS6 => ?_
                  have hcard6 : S6.card = c.2.1 := (Finset.mem_powersetCard.1 hS6).2
                  have hsub6 : S6 ⊆ Finset.univ \ S4 := (Finset.mem_powersetCard.1 hS6).1
                  have hc6 : (((Finset.univ : Finset Idx) \ S4) \ S6).card = 2 ^ subtreeHeight - n4Of c - c.2.1 := by
                    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub6, hc4, hcard6]
                  rw [Finset.card_biUnion]
                  · calc _ = ∑ _S7 ∈ (((Finset.univ : Finset Idx) \ S4) \ S6).powersetCard c.2.2.1,
                          Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1) c.2.2.2.1 *
                            Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1 - c.2.2.2.1) c.2.2.2.2 := by
                          refine Finset.sum_congr rfl fun S7 hS7 => ?_
                          have hcard7 : S7.card = c.2.2.1 := (Finset.mem_powersetCard.1 hS7).2
                          have hsub7 : S7 ⊆ (Finset.univ \ S4) \ S6 := (Finset.mem_powersetCard.1 hS7).1
                          have hc7 : ((((Finset.univ : Finset Idx) \ S4) \ S6) \ S7).card =
                              2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1 := by
                            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub7, hc6, hcard7]
                          rw [Finset.card_biUnion]
                          · calc _ = ∑ _S8 ∈ ((((Finset.univ : Finset Idx) \ S4) \ S6) \ S7).powersetCard c.2.2.2.1,
                                  Nat.choose (2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1 - c.2.2.2.1) c.2.2.2.2 := by
                                  refine Finset.sum_congr rfl fun S8 hS8 => ?_
                                  have hcard8 : S8.card = c.2.2.2.1 := (Finset.mem_powersetCard.1 hS8).2
                                  have hsub8 : S8 ⊆ ((Finset.univ \ S4) \ S6) \ S7 := (Finset.mem_powersetCard.1 hS8).1
                                  rw [Finset.card_map, Finset.card_powersetCard, Finset.card_sdiff,
                                    Finset.inter_eq_left.2 hsub8, hc7, hcard8]
                              _ = _ := by
                                  rw [Finset.sum_const, Finset.card_powersetCard, hc7, smul_eq_mul]
                          · intro S8₁ _ S8₂ _ hne
                            refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
                            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
                            obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
                            exact hne (by injection h2 with _ h2; injection h2 with _ h2; injection h2 with _ h2; injection h2 with h3 _; exact h3.symm)
                      _ = _ := by
                          rw [Finset.sum_const, Finset.card_powersetCard, hc6, smul_eq_mul]; ring
                  · intro S7₁ _ S7₂ _ hne
                    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
                    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
                    obtain ⟨_, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, h2⟩ := hx2
                    exact hne (by injection h2 with _ h2; injection h2 with _ h2; injection h2 with h3 _; exact h3.symm)
              _ = _ := by
                  rw [Finset.sum_const, Finset.card_powersetCard, hc4, smul_eq_mul]; ring
          · intro S6₁ _ S6₂ _ hne
            refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
            simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
            obtain ⟨_, _, _, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, _, _, h2⟩ := hx2
            exact hne (by injection h2 with _ h2; injection h2 with h3 _; exact h3.symm)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powersetCard, hM, smul_eq_mul]; ring
  · intro S4₁ _ S4₂ _ hne
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := hx2
    exact hne (by injection h2 with h3 _; exact h3.symm)

theorem cellTuples_info {c : Cell} {t : Finset Idx × Finset Idx × Finset Idx × Finset Idx × Finset Idx}
    (ht : t ∈ cellTuples c) :
    t.1.card = n4Of c ∧ t.2.1.card = c.2.1 ∧ t.2.2.1.card = c.2.2.1 ∧
    t.2.2.2.1.card = c.2.2.2.1 ∧ t.2.2.2.2.card = c.2.2.2.2 ∧
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2.1 ∧ Disjoint t.1 t.2.2.2.1 ∧ Disjoint t.1 t.2.2.2.2 ∧
    Disjoint t.2.1 t.2.2.1 ∧ Disjoint t.2.1 t.2.2.2.1 ∧ Disjoint t.2.1 t.2.2.2.2 ∧
    Disjoint t.2.2.1 t.2.2.2.1 ∧ Disjoint t.2.2.1 t.2.2.2.2 ∧ Disjoint t.2.2.2.1 t.2.2.2.2 := by
  rcases t with ⟨S4, S6, S7, S8, S9⟩
  unfold cellTuples at ht
  simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_powersetCard, Prod.mk.injEq] at ht
  obtain ⟨S4', ⟨_, h4⟩, S6', ⟨h6s, h6⟩, S7', ⟨h7s, h7⟩, S8', ⟨h8s, h8⟩, S9', ⟨h9s, h9⟩, rfl, rfl, rfl, rfl, rfl⟩ := ht
  refine ⟨h4, h6, h7, h8, h9,
    Finset.disjoint_left.2 fun l hl4 hl6 => (Finset.mem_sdiff.1 (h6s hl6)).2 hl4,
    Finset.disjoint_left.2 fun l hl4 hl7 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h7s hl7)).1).2 hl4,
    Finset.disjoint_left.2 fun l hl4 hl8 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h8s hl8)).1).1).2 hl4,
    Finset.disjoint_left.2 fun l hl4 hl9 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h9s hl9)).1).1).1).2 hl4,
    Finset.disjoint_left.2 fun l hl6 hl7 => (Finset.mem_sdiff.1 (h7s hl7)).2 hl6,
    Finset.disjoint_left.2 fun l hl6 hl8 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h8s hl8)).1).2 hl6,
    Finset.disjoint_left.2 fun l hl6 hl9 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h9s hl9)).1).1).2 hl6,
    Finset.disjoint_left.2 fun l hl7 hl8 => (Finset.mem_sdiff.1 (h8s hl8)).2 hl7,
    Finset.disjoint_left.2 fun l hl7 hl9 => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (h9s hl9)).1).2 hl7,
    Finset.disjoint_left.2 fun l hl8 hl9 => (Finset.mem_sdiff.1 (h9s hl9)).2 hl8⟩

/-- Every `k` in `isCell c` matches a unique tuple in `cellTuples c`. -/
theorem isCell_indicator_eq_sum (c : Cell) (k : Idx → ℕ) (v : ℝ≥0∞) :
    (if isCell c k then v else 0) =
      ∑ t ∈ cellTuples c, if isFixedCell (smCut c) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 k then v else 0 := by
  classical
  have hsm_le : smCut c ≤ 5 := by unfold smCut; split_ifs <;> norm_num
  by_cases hc : isCell c k
  · rw [ite_eq_left hc]
    set S40 : Finset Idx := if c.1.isSome then Finset.univ.filter (k · = 4) else ∅
    set t0 : Finset Idx × Finset Idx × Finset Idx × Finset Idx × Finset Idx :=
      (S40, Finset.univ.filter (k · = 5), Finset.univ.filter (k · = 6),
       Finset.univ.filter (k · = 7), Finset.univ.filter (k · = 8))
    have hS40_card : S40.card = n4Of c := by
      rcases hc1 : c.1 with _ | k4
      · simp [S40, n4Of, hc1]
      · have h4 := hc.1; rw [hc1] at h4
        simp [S40, n4Of, hc1, h4]
    have hS40_val : ∀ l ∈ S40, k l = 4 := by
      intro l hl; dsimp only [S40] at hl; split_ifs at hl
      · exact (Finset.mem_filter.1 hl).2
      · exact absurd hl (Finset.notMem_empty l)
    have ht0_mem : t0 ∈ cellTuples c := by
      unfold cellTuples
      simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_powersetCard]
      refine ⟨t0.1, ⟨Finset.subset_univ _, hS40_card⟩, t0.2.1, ⟨?_, hc.2.1⟩,
        t0.2.2.1, ⟨?_, hc.2.2.1⟩, t0.2.2.2.1, ⟨?_, hc.2.2.2.1⟩, t0.2.2.2.2, ⟨?_, hc.2.2.2.2.1⟩, rfl⟩
      · intro l hl; rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, fun h4 => by have := hS40_val l h4; simp [t0] at hl; omega⟩
      · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff]
        exact ⟨⟨Finset.mem_univ _, fun h4 => by have := hS40_val l h4; simp [t0] at hl; omega⟩, fun h6 => by simp [t0] at hl h6; omega⟩
      · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
        exact ⟨⟨⟨Finset.mem_univ _, fun h4 => by have := hS40_val l h4; simp [t0] at hl; omega⟩, fun h6 => by simp [t0] at hl h6; omega⟩, fun h7 => by simp [t0] at hl h7; omega⟩
      · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
        exact ⟨⟨⟨⟨Finset.mem_univ _, fun h4 => by have := hS40_val l h4; simp [t0] at hl; omega⟩, fun h6 => by simp [t0] at hl h6; omega⟩, fun h7 => by simp [t0] at hl h7; omega⟩, fun h8 => by simp [t0] at hl h8; omega⟩
    have ht0_fix : isFixedCell (smCut c) t0.1 t0.2.1 t0.2.2.1 t0.2.2.2.1 t0.2.2.2.2 k := by
      refine ⟨hS40_val, fun l hl => (Finset.mem_filter.1 hl).2, fun l hl => (Finset.mem_filter.1 hl).2,
        fun l hl => (Finset.mem_filter.1 hl).2, fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      intro l h4 h6 h7 h8 h9
      simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and] at h6 h7 h8 h9
      have h9le := hc.2.2.2.2.2 l
      unfold smCut; cases hopt : c.1
      · simp; omega
      · simp only [Option.isSome_some, ↓reduceIte]
        simp only [t0, S40, hopt, Option.isSome_some, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h4
        omega
    rw [Finset.sum_eq_single t0]
    · exact (ite_eq_left ht0_fix).symm
    · intro t ht hne
      refine ite_eq_right fun hfix => hne ?_
      have hd := cellTuples_info ht
      have heq4 : t.1 = t0.1 := by
        cases hopt : c.1
        · have hc0 : t.1.card = 0 := by rw [hd.1]; simp [n4Of, hopt]
          simp [t0, S40, hopt, Finset.card_eq_zero.1 hc0]
        · ext l; simp only [t0, S40, hopt, Option.isSome_some, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact hfix.1 l
          · intro hk4; by_contra hnot4
            have h6 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
            have h7 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
            have h8 : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
            have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
            have hlt := hfix.2.2.2.2.2 l hnot4 h6 h7 h8 h9
            simp [smCut, hopt] at hlt; omega
      have heq6 : t.2.1 = t0.2.1 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.2.1 l
        · intro hk6; by_contra hnot6
          have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
          have h7 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
          have h8 : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
          have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
          have := hfix.2.2.2.2.2 l h4 hnot6 h7 h8 h9; omega
      have heq7 : t.2.2.1 = t0.2.2.1 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.2.2.1 l
        · intro hk7; by_contra hnot7
          have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
          have h6 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
          have h8 : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
          have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
          have := hfix.2.2.2.2.2 l h4 h6 hnot7 h8 h9; omega
      have heq8 : t.2.2.2.1 = t0.2.2.2.1 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.2.2.2.1 l
        · intro hk8; by_contra hnot8
          have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
          have h6 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
          have h7 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
          have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
          have := hfix.2.2.2.2.2 l h4 h6 h7 hnot8 h9; omega
      have heq9 : t.2.2.2.2 = t0.2.2.2.2 := by
        ext l; simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact hfix.2.2.2.2.1 l
        · intro hk9; by_contra hnot9
          have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
          have h6 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
          have h7 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
          have h8 : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
          have := hfix.2.2.2.2.2 l h4 h6 h7 h8 hnot9; omega
      exact Prod.ext heq4 (Prod.ext heq6 (Prod.ext heq7 (Prod.ext heq8 heq9)))
    · intro h; exact absurd ht0_mem h
  · rw [ite_eq_right hc]
    symm; refine Finset.sum_eq_zero fun t ht => ite_eq_right fun hfix => hc ?_
    have hd := cellTuples_info ht
    have h4_match : match c.1 with | none => True | some k4 => (Finset.univ.filter fun l => k l = 4).card = k4 := by
      cases hopt : c.1 with
      | none => trivial
      | some k4 =>
          have h4eq : Finset.univ.filter (k · = 4) = t.1 := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hk4; by_contra hnot4
              have h6 : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
              have h7 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
              have h8 : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
              have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
              have hlt := hfix.2.2.2.2.2 l hnot4 h6 h7 h8 h9
              simp [smCut, hopt] at hlt; omega
            · exact hfix.1 l
          rw [h4eq, hd.1]; simp [n4Of, hopt]
    have h6 : Finset.univ.filter (k · = 5) = t.2.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk6; by_contra hnot6
        have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
        have h7 : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
        have h8 : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
        have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
        have := hfix.2.2.2.2.2 l h4 hnot6 h7 h8 h9; omega
      · exact hfix.2.1 l
    have h7 : Finset.univ.filter (k · = 6) = t.2.2.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk7; by_contra hnot7
        have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
        have h6' : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
        have h8 : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
        have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
        have := hfix.2.2.2.2.2 l h4 h6' hnot7 h8 h9; omega
      · exact hfix.2.2.1 l
    have h8 : Finset.univ.filter (k · = 7) = t.2.2.2.1 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk8; by_contra hnot8
        have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
        have h6' : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
        have h7' : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
        have h9 : l ∉ t.2.2.2.2 := fun h => by have := hfix.2.2.2.2.1 l h; omega
        have := hfix.2.2.2.2.2 l h4 h6' h7' hnot8 h9; omega
      · exact hfix.2.2.2.1 l
    have h9 : Finset.univ.filter (k · = 8) = t.2.2.2.2 := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk9; by_contra hnot9
        have h4 : l ∉ t.1 := fun h => by have := hfix.1 l h; omega
        have h6' : l ∉ t.2.1 := fun h => by have := hfix.2.1 l h; omega
        have h7' : l ∉ t.2.2.1 := fun h => by have := hfix.2.2.1 l h; omega
        have h8' : l ∉ t.2.2.2.1 := fun h => by have := hfix.2.2.2.1 l h; omega
        have := hfix.2.2.2.2.2 l h4 h6' h7' h8' hnot9; omega
      · exact hfix.2.2.2.2.1 l
    refine ⟨h4_match, by rw [h6, hd.2.1], by rw [h7, hd.2.2.1], by rw [h8, hd.2.2.2.1], by rw [h9, hd.2.2.2.2.1], fun l => ?_⟩
    by_cases h0 : l ∈ t.1
    · have := hfix.1 l h0; omega
    · by_cases h1 : l ∈ t.2.1
      · have := hfix.2.1 l h1; omega
      · by_cases h2 : l ∈ t.2.2.1
        · have := hfix.2.2.1 l h2; omega
        · by_cases h3 : l ∈ t.2.2.2.1
          · have := hfix.2.2.2.1 l h3; omega
          · by_cases h4' : l ∈ t.2.2.2.2
            · have := hfix.2.2.2.2.1 l h4'; omega
            · have := hfix.2.2.2.2.2 l h0 h1 h2 h3 h4'; omega

/-- Helper: there exists a permutation of `Idx` mapping any pairwise-disjoint 5-tuple of given sizes
to any other pairwise-disjoint 5-tuple of the same sizes. -/
theorem exists_perm_of_cellTuples {c : Cell}
    {t1 t2 : Finset Idx × Finset Idx × Finset Idx × Finset Idx × Finset Idx}
    (ht1 : t1 ∈ cellTuples c) (ht2 : t2 ∈ cellTuples c) :
    ∃ σ : Equiv.Perm Idx,
      (∀ l, l ∈ t1.1 ↔ σ l ∈ t2.1) ∧ (∀ l, l ∈ t1.2.1 ↔ σ l ∈ t2.2.1) ∧
      (∀ l, l ∈ t1.2.2.1 ↔ σ l ∈ t2.2.2.1) ∧ (∀ l, l ∈ t1.2.2.2.1 ↔ σ l ∈ t2.2.2.2.1) ∧
      (∀ l, l ∈ t1.2.2.2.2 ↔ σ l ∈ t2.2.2.2.2) := by
  classical
  obtain ⟨c1_4, c1_6, c1_7, c1_8, c1_9, d1_46, d1_47, d1_48, d1_49, d1_67, d1_68, d1_69, d1_78, d1_79, d1_89⟩ := cellTuples_info ht1
  obtain ⟨c2_4, c2_6, c2_7, c2_8, c2_9, d2_46, d2_47, d2_48, d2_49, d2_67, d2_68, d2_69, d2_78, d2_79, d2_89⟩ := cellTuples_info ht2
  let R1 := Finset.univ \ (t1.1 ∪ t1.2.1 ∪ t1.2.2.1 ∪ t1.2.2.2.1 ∪ t1.2.2.2.2)
  let R2 := Finset.univ \ (t2.1 ∪ t2.2.1 ∪ t2.2.2.1 ∪ t2.2.2.2.1 ∪ t2.2.2.2.2)
  have hcardU1 : (t1.1 ∪ t1.2.1 ∪ t1.2.2.1 ∪ t1.2.2.2.1 ∪ t1.2.2.2.2).card = cellSum c := by
    unfold cellSum
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, c1_4, c1_6, c1_7, c1_8, c1_9]
    · exact d1_46
    · exact Finset.disjoint_union_left.2 ⟨d1_47, d1_67⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d1_48, d1_68⟩, d1_78⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d1_49, d1_69⟩, d1_79⟩, d1_89⟩
  have hcardU2 : (t2.1 ∪ t2.2.1 ∪ t2.2.2.1 ∪ t2.2.2.2.1 ∪ t2.2.2.2.2).card = cellSum c := by
    unfold cellSum
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, c2_4, c2_6, c2_7, c2_8, c2_9]
    · exact d2_46
    · exact Finset.disjoint_union_left.2 ⟨d2_47, d2_67⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d2_48, d2_68⟩, d2_78⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d2_49, d2_69⟩, d2_79⟩, d2_89⟩
  have hR : R1.card = R2.card := by
    simp only [R1, R2, Finset.card_sdiff, Finset.inter_univ, hcardU1, hcardU2]
  let e4 : {x // x ∈ t1.1} ≃ {x // x ∈ t2.1} := Fintype.equivOfCardEq (by simp [c1_4, c2_4])
  let e6 : {x // x ∈ t1.2.1} ≃ {x // x ∈ t2.2.1} := Fintype.equivOfCardEq (by simp [c1_6, c2_6])
  let e7 : {x // x ∈ t1.2.2.1} ≃ {x // x ∈ t2.2.2.1} := Fintype.equivOfCardEq (by simp [c1_7, c2_7])
  let e8 : {x // x ∈ t1.2.2.2.1} ≃ {x // x ∈ t2.2.2.2.1} := Fintype.equivOfCardEq (by simp [c1_8, c2_8])
  let e9 : {x // x ∈ t1.2.2.2.2} ≃ {x // x ∈ t2.2.2.2.2} := Fintype.equivOfCardEq (by simp [c1_9, c2_9])
  let eR : {x // x ∈ R1} ≃ {x // x ∈ R2} := Fintype.equivOfCardEq (by simp [hR])
  have hR1_mem : ∀ {x}, x ∉ t1.1 → x ∉ t1.2.1 → x ∉ t1.2.2.1 → x ∉ t1.2.2.2.1 → x ∉ t1.2.2.2.2 → x ∈ R1 :=
    fun n4 n6 n7 n8 n9 => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨⟨n4, n6⟩, n7⟩, n8⟩, n9⟩⟩
  have hR2_mem : ∀ {x}, x ∉ t2.1 → x ∉ t2.2.1 → x ∉ t2.2.2.1 → x ∉ t2.2.2.2.1 → x ∉ t2.2.2.2.2 → x ∈ R2 :=
    fun n4 n6 n7 n8 n9 => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨⟨n4, n6⟩, n7⟩, n8⟩, n9⟩⟩
  let f : Idx → Idx := fun l =>
    if h4' : l ∈ t1.1 then (e4 ⟨l, h4'⟩).1
    else if h6' : l ∈ t1.2.1 then (e6 ⟨l, h6'⟩).1
    else if h7' : l ∈ t1.2.2.1 then (e7 ⟨l, h7'⟩).1
    else if h8' : l ∈ t1.2.2.2.1 then (e8 ⟨l, h8'⟩).1
    else if h9' : l ∈ t1.2.2.2.2 then (e9 ⟨l, h9'⟩).1
    else (eR ⟨l, hR1_mem h4' h6' h7' h8' h9'⟩).1
  let g : Idx → Idx := fun l =>
    if h4' : l ∈ t2.1 then (e4.symm ⟨l, h4'⟩).1
    else if h6' : l ∈ t2.2.1 then (e6.symm ⟨l, h6'⟩).1
    else if h7' : l ∈ t2.2.2.1 then (e7.symm ⟨l, h7'⟩).1
    else if h8' : l ∈ t2.2.2.2.1 then (e8.symm ⟨l, h8'⟩).1
    else if h9' : l ∈ t2.2.2.2.2 then (e9.symm ⟨l, h9'⟩).1
    else (eR.symm ⟨l, hR2_mem h4' h6' h7' h8' h9'⟩).1
  have hnot : ∀ {A B : Finset Idx}, Disjoint A B → ∀ {x}, x ∈ A → x ∉ B :=
    fun hd _ hx => Finset.disjoint_left.1 hd hx
  have hR2_not : ∀ {x}, x ∈ R2 → x ∉ t2.1 ∧ x ∉ t2.2.1 ∧ x ∉ t2.2.2.1 ∧ x ∉ t2.2.2.2.1 ∧ x ∉ t2.2.2.2.2 := fun hx => by
    simp only [R2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
    exact ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, hx.2⟩
  have hR1_not : ∀ {x}, x ∈ R1 → x ∉ t1.1 ∧ x ∉ t1.2.1 ∧ x ∉ t1.2.2.1 ∧ x ∉ t1.2.2.2.1 ∧ x ∉ t1.2.2.2.2 := fun hx => by
    simp only [R1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
    exact ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, hx.2⟩
  have hgf : Function.LeftInverse g f := fun l => by
    dsimp only [f, g]
    by_cases h4' : l ∈ t1.1
    · rw [dite_eq_left h4']; have hm := (e4 ⟨l, h4'⟩).2; rw [dite_eq_left hm]; exact congrArg Subtype.val (e4.symm_apply_apply _)
    · rw [dite_eq_right h4']
      by_cases h6' : l ∈ t1.2.1
      · rw [dite_eq_left h6']; have hm := (e6 ⟨l, h6'⟩).2
        rw [dite_eq_right (hnot d2_46.symm hm), dite_eq_left hm]; exact congrArg Subtype.val (e6.symm_apply_apply _)
      · rw [dite_eq_right h6']
        by_cases h7' : l ∈ t1.2.2.1
        · rw [dite_eq_left h7']; have hm := (e7 ⟨l, h7'⟩).2
          rw [dite_eq_right (hnot d2_47.symm hm), dite_eq_right (hnot d2_67.symm hm), dite_eq_left hm]
          exact congrArg Subtype.val (e7.symm_apply_apply _)
        · rw [dite_eq_right h7']
          by_cases h8' : l ∈ t1.2.2.2.1
          · rw [dite_eq_left h8']; have hm := (e8 ⟨l, h8'⟩).2
            rw [dite_eq_right (hnot d2_48.symm hm), dite_eq_right (hnot d2_68.symm hm),
              dite_eq_right (hnot d2_78.symm hm), dite_eq_left hm]
            exact congrArg Subtype.val (e8.symm_apply_apply _)
          · rw [dite_eq_right h8']
            by_cases h9' : l ∈ t1.2.2.2.2
            · rw [dite_eq_left h9']; have hm := (e9 ⟨l, h9'⟩).2
              rw [dite_eq_right (hnot d2_49.symm hm), dite_eq_right (hnot d2_69.symm hm),
                dite_eq_right (hnot d2_79.symm hm), dite_eq_right (hnot d2_89.symm hm), dite_eq_left hm]
              exact congrArg Subtype.val (e9.symm_apply_apply _)
            · rw [dite_eq_right h9']; have hm := (eR ⟨l, hR1_mem h4' h6' h7' h8' h9'⟩).2
              obtain ⟨n4, n6, n7, n8, n9⟩ := hR2_not hm
              rw [dite_eq_right n4, dite_eq_right n6, dite_eq_right n7, dite_eq_right n8, dite_eq_right n9]
              exact congrArg Subtype.val (eR.symm_apply_apply _)
  have hfg : Function.RightInverse g f := fun l => by
    dsimp only [f, g]
    by_cases h4' : l ∈ t2.1
    · rw [dite_eq_left h4']; have hm := (e4.symm ⟨l, h4'⟩).2; rw [dite_eq_left hm]; exact congrArg Subtype.val (e4.apply_symm_apply _)
    · rw [dite_eq_right h4']
      by_cases h6' : l ∈ t2.2.1
      · rw [dite_eq_left h6']; have hm := (e6.symm ⟨l, h6'⟩).2
        rw [dite_eq_right (hnot d1_46.symm hm), dite_eq_left hm]; exact congrArg Subtype.val (e6.apply_symm_apply _)
      · rw [dite_eq_right h6']
        by_cases h7' : l ∈ t2.2.2.1
        · rw [dite_eq_left h7']; have hm := (e7.symm ⟨l, h7'⟩).2
          rw [dite_eq_right (hnot d1_47.symm hm), dite_eq_right (hnot d1_67.symm hm), dite_eq_left hm]
          exact congrArg Subtype.val (e7.apply_symm_apply _)
        · rw [dite_eq_right h7']
          by_cases h8' : l ∈ t2.2.2.2.1
          · rw [dite_eq_left h8']; have hm := (e8.symm ⟨l, h8'⟩).2
            rw [dite_eq_right (hnot d1_48.symm hm), dite_eq_right (hnot d1_68.symm hm),
              dite_eq_right (hnot d1_78.symm hm), dite_eq_left hm]
            exact congrArg Subtype.val (e8.apply_symm_apply _)
          · rw [dite_eq_right h8']
            by_cases h9' : l ∈ t2.2.2.2.2
            · rw [dite_eq_left h9']; have hm := (e9.symm ⟨l, h9'⟩).2
              rw [dite_eq_right (hnot d1_49.symm hm), dite_eq_right (hnot d1_69.symm hm),
                dite_eq_right (hnot d1_79.symm hm), dite_eq_right (hnot d1_89.symm hm), dite_eq_left hm]
              exact congrArg Subtype.val (e9.apply_symm_apply _)
            · rw [dite_eq_right h9']; have hm := (eR.symm ⟨l, hR2_mem h4' h6' h7' h8' h9'⟩).2
              obtain ⟨n4, n6, n7, n8, n9⟩ := hR1_not hm
              rw [dite_eq_right n4, dite_eq_right n6, dite_eq_right n7, dite_eq_right n8, dite_eq_right n9]
              exact congrArg Subtype.val (eR.apply_symm_apply _)
  let σ : Equiv.Perm Idx := ⟨f, g, hgf, hfg⟩
  refine ⟨σ, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · constructor
    · intro hl; change f l ∈ t2.1; dsimp only [f]; rw [dite_eq_left hl]; exact (e4 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.1 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]; rw [dite_eq_left hfl]; exact (e4.symm ⟨f l, hfl⟩).2
  · constructor
    · intro hl; change f l ∈ t2.2.1; dsimp only [f]
      rw [dite_eq_right (hnot d1_46.symm hl), dite_eq_left hl]; exact (e6 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.2.1 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]
      rw [dite_eq_right (hnot d2_46.symm hfl), dite_eq_left hfl]; exact (e6.symm ⟨f l, hfl⟩).2
  · constructor
    · intro hl; change f l ∈ t2.2.2.1; dsimp only [f]
      rw [dite_eq_right (hnot d1_47.symm hl), dite_eq_right (hnot d1_67.symm hl), dite_eq_left hl]
      exact (e7 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.2.2.1 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]
      rw [dite_eq_right (hnot d2_47.symm hfl), dite_eq_right (hnot d2_67.symm hfl), dite_eq_left hfl]
      exact (e7.symm ⟨f l, hfl⟩).2
  · constructor
    · intro hl; change f l ∈ t2.2.2.2.1; dsimp only [f]
      rw [dite_eq_right (hnot d1_48.symm hl), dite_eq_right (hnot d1_68.symm hl),
        dite_eq_right (hnot d1_78.symm hl), dite_eq_left hl]
      exact (e8 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.2.2.2.1 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]
      rw [dite_eq_right (hnot d2_48.symm hfl), dite_eq_right (hnot d2_68.symm hfl),
        dite_eq_right (hnot d2_78.symm hfl), dite_eq_left hfl]
      exact (e8.symm ⟨f l, hfl⟩).2
  · constructor
    · intro hl; change f l ∈ t2.2.2.2.2; dsimp only [f]
      rw [dite_eq_right (hnot d1_49.symm hl), dite_eq_right (hnot d1_69.symm hl),
        dite_eq_right (hnot d1_79.symm hl), dite_eq_right (hnot d1_89.symm hl), dite_eq_left hl]
      exact (e9 ⟨l, hl⟩).2
    · intro hfl; change f l ∈ t2.2.2.2.2 at hfl; have hgf' := hgf l; rw [← hgf']; dsimp only [g]
      rw [dite_eq_right (hnot d2_49.symm hfl), dite_eq_right (hnot d2_69.symm hfl),
        dite_eq_right (hnot d2_79.symm hfl), dite_eq_right (hnot d2_89.symm hfl), dite_eq_left hfl]
      exact (e9.symm ⟨f l, hfl⟩).2

/-- Helper: collapsing `poisList` on a list of fixed-count pairs `ps`. -/
theorem poisList_fixed_pairs (μ : ℝ≥0) :
    ∀ (ps : List (Idx × ℕ)), (ps.map Prod.fst).Nodup →
      ∀ (G : (Idx → ℕ) → ℝ≥0∞) (k : Idx → ℕ), (∀ p ∈ ps, k p.1 = 0) →
        poisList μ (ps.map Prod.fst) (fun x => if ∀ p ∈ ps, x p.1 = p.2 then G x else 0) k =
          (ps.map fun p => poisW μ p.2).prod * G (k + fun l => match ps.find? (fun p => decide (p.1 = l)) with
            | some (_, j) => j | none => 0)
  | [], _, G, k, _ => by
      simp only [List.map_nil, poisList, List.prod_nil, one_mul, List.not_mem_nil, false_implies,
        forall_const, ite_true, List.find?_nil]
      apply congrArg G; funext l; simp only [Pi.add_apply, add_zero]
  | (l, j) :: ps, hnd, G, k, hk0 => by
      have hl_not : l ∉ ps.map Prod.fst := (List.nodup_cons.1 hnd).1
      have hps_nd : (ps.map Prod.fst).Nodup := (List.nodup_cons.1 hnd).2
      simp only [List.map_cons, poisList, List.prod_cons]
      have h1 : ∀ x : Idx → ℕ, (∀ j0, j0 ∉ ps.map Prod.fst → x j0 = k j0) →
          pois μ l (fun y => if ∀ p ∈ (l, j) :: ps, y p.1 = p.2 then G y else 0) x =
            poisW μ j * (if ∀ p ∈ ps, x p.1 = p.2 then G (x + (Pi.single l j : Idx → ℕ)) else 0) := by
        intro x hx
        have hxl : x l = 0 := (hx l hl_not).trans (hk0 (l, j) List.mem_cons_self)
        unfold pois
        rw [tsum_eq_single j]
        · dsimp only
          have hcond : (∀ p ∈ (l, j) :: ps, (x + (Pi.single l j : Idx → ℕ)) p.1 = p.2) ↔ (∀ p ∈ ps, x p.1 = p.2) := by
            constructor
            · intro h p hp
              have hne : p.1 ≠ l := fun he => hl_not (he ▸ List.mem_map_of_mem hp)
              have := h p (List.mem_cons_of_mem _ hp)
              simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using this
            · intro h p hp
              rcases List.mem_cons.1 hp with rfl | hp'
              · simp [Pi.add_apply, hxl]
              · have hne : p.1 ≠ l := fun he => hl_not (he ▸ List.mem_map_of_mem hp')
                simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using h p hp'
          by_cases hc : ∀ p ∈ ps, x p.1 = p.2
          · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h => hc (hcond.1 h)), ite_eq_right hc, mul_zero]
        · intro n hn
          dsimp only
          have hne : (x + (Pi.single l n : Idx → ℕ)) l ≠ j := by simp [Pi.add_apply, hxl, hn]
          rw [ite_eq_right (fun h => hne (h (l, j) List.mem_cons_self)), mul_zero]
      rw [poisList_congr_off μ (ps.map Prod.fst) k h1, poisList_const_mul,
        poisList_fixed_pairs μ ps hps_nd (fun x => G (x + (Pi.single l j : Idx → ℕ))) k
          (fun p hp => hk0 p (List.mem_cons_of_mem _ hp))]
      rw [← mul_assoc]; congr 1
      apply congrArg G; funext x
      simp only [Pi.add_apply, List.find?_cons]
      by_cases hxl : l = x
      · subst hxl
        have hnone : ps.find? (fun p => decide (p.1 = l)) = none :=
          List.find?_eq_none.2 fun p hp => by
            simp only [decide_eq_true_eq]; exact fun he => hl_not (he ▸ List.mem_map_of_mem hp)
        simp [hnone]
      · have hne : x ≠ l := Ne.symm hxl
        simp [hxl, Pi.single_eq_of_ne hne]

/-- Helper: collapsing `poisList` on a list of small-count (`< K`) indices into `avgListSmK`. -/
theorem poisList_small_avgL (μ : ℝ≥0) {K : ℕ} (hK : 0 < K) (f : Multiset View → ℝ≥0∞) :
    ∀ (ls : List Idx), ls.Nodup →
      ∀ (k : Idx → ℕ) (d : Multiset View), (∀ l ∈ ls, k l = 0) →
        poisList μ ls (fun x => if ∀ l ∈ ls, x l < K then
            avgL f (ls.flatMap fun l => List.replicate (x l) l) d else 0) k =
          pSmK μ K ^ ls.length * avgListSmK μ K f ls d
  | [], _, k, d, _ => by simp [poisList, avgL, avgListSmK]
  | l :: ls, hnd, k, d, hk0 => by
      have hl_not : l ∉ ls := (List.nodup_cons.1 hnd).1
      have hls_nd : ls.Nodup := (List.nodup_cons.1 hnd).2
      simp only [List.length_cons, pow_succ', poisList]
      have hflat : ∀ (x : Idx → ℕ) (n : ℕ),
          ((l :: ls).flatMap fun a => List.replicate ((x + (Pi.single l n : Idx → ℕ)) a) a) =
            List.replicate (x l + n) l ++ (ls.flatMap fun a => List.replicate (x a) a) := fun x n => by
        simp only [List.flatMap_cons, Pi.add_apply, Pi.single_eq_same]
        congr 1; refine List.flatMap_congr fun a ha => ?_
        have hne : a ≠ l := fun he => hl_not (he ▸ ha)
        rw [Pi.single_eq_of_ne hne, add_zero]
      have havg_app : ∀ (A B : List Idx) (e : Multiset View),
          avgL f (A ++ B) e = avgL (fun e' => avgL f B e') A e := by
        intro A B; induction A with
        | nil => intro _; rfl
        | cons a A ih => intro e; simp only [List.cons_append, avgL]; congr 1; funext m; exact ih _
      have h1 : ∀ x : Idx → ℕ, (∀ j, j ∉ ls → x j = k j) →
          pois μ l (fun y => if ∀ a ∈ l :: ls, y a < K then
              avgL f ((l :: ls).flatMap fun a => List.replicate (y a) a) d else 0) x =
            pSmK μ K * ∑ n ∈ Finset.range K, pCondK μ K n *
              avgN (fun Xs => if ∀ a ∈ ls, x a < K then
                avgL f (ls.flatMap fun a => List.replicate (x a) a) (d + Xs.map (l, ·)) else 0) n 0 := by
        intro x hx
        have hxl : x l = 0 := (hx l hl_not).trans (hk0 l List.mem_cons_self)
        unfold pois
        rw [tsum_eq_sum (s := Finset.range K)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          dsimp only
          have hnK : n < K := Finset.mem_range.1 hn
          have hp_eq : pSmK μ K * pCondK μ K n = poisW μ n := by
            unfold pCondK
            exact ENNReal.mul_div_cancel (pSmK_pos μ hK).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (pSmK_le_one μ K))
          rw [← mul_assoc, hp_eq]
          congr 1
          have hcond : (∀ a ∈ l :: ls, (x + (Pi.single l n : Idx → ℕ)) a < K) ↔ (∀ a ∈ ls, x a < K) := by
            constructor
            · intro h a ha
              have hne : a ≠ l := fun he => hl_not (he ▸ ha)
              simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using h a (List.mem_cons_of_mem _ ha)
            · intro h a ha
              rcases List.mem_cons.1 ha with rfl | ha'
              · simpa [Pi.add_apply, hxl] using hnK
              · have hne : a ≠ l := fun he => hl_not (he ▸ ha')
                simpa [Pi.add_apply, Pi.single_eq_of_ne hne] using h a ha'
          by_cases hc : ∀ a ∈ ls, x a < K
          · rw [ite_eq_left (hcond.2 hc), hflat, hxl, zero_add, havg_app,
              ← avgN_eq_avgL_replicate]
            congr 1; funext Xs; exact (ite_eq_left hc).symm
          · rw [ite_eq_right (fun h => hc (hcond.1 h))]
            have h0 : (fun Xs : Multiset (FTree → FLeaf) => if ∀ a ∈ ls, x a < K then
                avgL f (ls.flatMap fun a => List.replicate (x a) a) (d + Xs.map (l, ·)) else 0) = fun _ => 0 :=
              funext fun _ => ite_eq_right hc
            rw [h0, avgN_const]
        · intro n hn
          dsimp only
          have hgt : ¬ n < K := by simp [Finset.mem_range] at hn; omega
          rw [ite_eq_right (fun h => hgt (by simpa [Pi.add_apply, hxl] using h l List.mem_cons_self)), mul_zero]
      rw [poisList_congr_off μ ls k h1, poisList_const_mul]
      have hcomm_sum : ∀ (S : Finset ℕ) (G : ℕ → (Idx → ℕ) → ℝ≥0∞),
          poisList μ ls (fun x => ∑ n ∈ S, G n x) k = ∑ n ∈ S, poisList μ ls (G n) k := by
        intro S G
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 ls k
        | insert a S ha ih =>
            have h' : (fun x => ∑ n ∈ insert a S, G n x) = fun x => G a x + ∑ n ∈ S, G n x :=
              funext fun x => Finset.sum_insert ha
            rw [h', poisList_add, ih, Finset.sum_insert ha]
      have hcomm_avgN : ∀ {U : Type} [Fintype U] [Nonempty U] (n : ℕ) (X : Multiset U)
          (G : Multiset U → (Idx → ℕ) → ℝ≥0∞),
          poisList μ ls (fun x => avgN (fun Y => G Y x) n X) k =
            avgN (fun Y => poisList μ ls (G Y) k) n X := by
        intro U _ _ n
        classical
        induction n with
        | zero => intro X G; rfl
        | succ n ih =>
            intro X G
            simp only [avgN]
            have hfa : ∀ (H : U → (Idx → ℕ) → ℝ≥0∞),
                poisList μ ls (fun x => freshAvg Finset.univ fun u => H u x) k =
                  freshAvg Finset.univ fun u => poisList μ ls (H u) k := fun H => by
              unfold freshAvg
              rw [poisList_const_mul]
              congr 1
              have hS : ∀ (S : Finset U),
                  poisList μ ls (fun x => ∑ u ∈ S, H u x) k = ∑ u ∈ S, poisList μ ls (H u) k := by
                intro S; induction S using Finset.induction_on with
                | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 ls k
                | insert u S hu ihS =>
                    have h' : (fun x => ∑ a ∈ insert u S, H a x) = fun x => H u x + ∑ a ∈ S, H a x :=
                      funext fun x => Finset.sum_insert hu
                    rw [h', poisList_add, ihS, Finset.sum_insert hu]
              exact hS Finset.univ
            rw [hfa]
            congr 1; funext u; exact ih (X + {u}) G
      rw [hcomm_sum, mul_assoc]; congr 1
      simp only [avgListSmK, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [poisList_const_mul, hcomm_avgN]
      have hrec : (fun Xs : Multiset (FTree → FLeaf) =>
          poisList μ ls (fun x => if ∀ a ∈ ls, x a < K then
            avgL f (ls.flatMap fun a => List.replicate (x a) a) (d + Xs.map (l, ·)) else 0) k) =
          fun Xs => pSmK μ K ^ ls.length * avgListSmK μ K f ls (d + Xs.map (l, ·)) :=
        funext fun Xs => poisList_small_avgL μ hK f ls hls_nd k (d + Xs.map (l, ·))
          (fun a ha => hk0 a (List.mem_cons_of_mem _ ha))
      rw [hrec, avgN_const_mul]; ring

/-- Canonical placement of cell `c`: exact evaluation of `poisIID` on `isFixedCell (smCut c) L4 L6 L7 L8 L9`. -/
theorem poisIID_isFixedCell_canon (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (f : Multiset View → ℝ≥0∞) :
    let L4 := (allIdx.take (n4Of c)).toFinset
    let L6 := ((allIdx.drop (n4Of c)).take c.2.1).toFinset
    let L7 := ((allIdx.drop (n4Of c + c.2.1)).take c.2.2.1).toFinset
    let L8 := ((allIdx.drop (n4Of c + c.2.1 + c.2.2.1)).take c.2.2.2.1).toFinset
    let L9 := ((allIdx.drop (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2).toFinset
    poisIID μ (fun k => if isFixedCell (smCut c) L4 L6 L7 L8 L9 k then avgK f k else 0) 0 =
      poisW μ 4 ^ n4Of c * poisW μ 5 ^ c.2.1 * poisW μ 6 ^ c.2.2.1 * poisW μ 7 ^ c.2.2.2.1 *
        poisW μ 8 ^ c.2.2.2.2 * pSmK μ (smCut c) ^ (2 ^ subtreeHeight - cellSum c) * cellExpect μ c f := by
  intro L4 L6 L7 L8 L9
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; unfold allIdx; exact Finset.nodup_toList _
  have hfix_nd := (List.nodup_append.1 hnd).1
  have hsm_nd := (List.nodup_append.1 hnd).2.1
  have hdisj := (List.nodup_append.1 hnd).2.2
  have hlen_a := allIdx_length
  have hlsm : (cellSmIdxs c).length = 2 ^ subtreeHeight - cellSum c := by
    unfold cellSmIdxs cellSum; simp [hlen_a]
  unfold poisIID
  change poisList μ allIdx _ 0 = _
  rw [← hsplit, poisList_append]
  have hcond_eq : ∀ x : Idx → ℕ,
      isFixedCell (smCut c) L4 L6 L7 L8 L9 x ↔
        (∀ p ∈ cellFixedPairs c, x p.1 = p.2) ∧ (∀ l ∈ cellSmIdxs c, x l < smCut c) := by
    intro x
    have hmem_all : ∀ l : Idx, l ∈ (cellFixedPairs c).map Prod.fst ++ cellSmIdxs c := fun l => by
      rw [hsplit]; unfold allIdx; exact Finset.mem_toList.2 (Finset.mem_univ l)
    constructor
    · intro hf
      refine ⟨fun p hp => ?_, fun l hl => ?_⟩
      · unfold cellFixedPairs at hp
        simp only [List.mem_append, List.mem_map] at hp
        rcases hp with ((((⟨a, ha, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩) | ⟨a, ha, h⟩)
        · cases h; exact hf.1 a (List.mem_toFinset.2 ha)
        · cases h; exact hf.2.1 a (List.mem_toFinset.2 ha)
        · cases h; exact hf.2.2.1 a (List.mem_toFinset.2 ha)
        · cases h; exact hf.2.2.2.1 a (List.mem_toFinset.2 ha)
        · cases h; exact hf.2.2.2.2.1 a (List.mem_toFinset.2 ha)
      · have hnot_fix : l ∉ (cellFixedPairs c).map Prod.fst := fun h => hdisj l h l hl rfl
        unfold cellFixedPairs at hnot_fix
        simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id',
          List.mem_append, not_or] at hnot_fix
        exact hf.2.2.2.2.2 l
          (by simpa [L4] using hnot_fix.1.1.1.1) (by simpa [L6] using hnot_fix.1.1.1.2)
          (by simpa [L7] using hnot_fix.1.1.2) (by simpa [L8] using hnot_fix.1.2)
          (by simpa [L9] using hnot_fix.2)
    · rintro ⟨hfix, hsm⟩
      have hget : ∀ (L : List Idx) (j : ℕ), (∀ p ∈ L.map (·, j), x p.1 = p.2) → ∀ l ∈ L.toFinset, x l = j :=
        fun L j h l hl => h (l, j) (List.mem_map_of_mem (List.mem_toFinset.1 hl))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hget (allIdx.take (n4Of c)) 4 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · exact hget ((allIdx.drop (n4Of c)).take c.2.1) 5 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · exact hget ((allIdx.drop (n4Of c + c.2.1)).take c.2.2.1) 6 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · exact hget ((allIdx.drop (n4Of c + c.2.1 + c.2.2.1)).take c.2.2.2.1) 7 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · exact hget ((allIdx.drop (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2) 8 fun p hp => hfix p (by unfold cellFixedPairs; simp only [List.mem_append]; tauto)
      · intro l h4 h6 h7 h8 h9
        rcases List.mem_append.1 (hmem_all l) with h | h
        · unfold cellFixedPairs at h
          simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id', List.mem_append] at h
          simp only [L4, L6, L7, L8, L9, List.mem_toFinset] at h4 h6 h7 h8 h9
          tauto
        · exact hsm l h
  have hinner : ∀ k : Idx → ℕ, (∀ l, l ∉ cellSmIdxs c → k l = 0) →
      poisList μ ((cellFixedPairs c).map Prod.fst)
        (fun x => if isFixedCell (smCut c) L4 L6 L7 L8 L9 x then avgK f x else 0) k =
        ((cellFixedPairs c).map fun p => poisW μ p.2).prod *
          (if ∀ l ∈ cellSmIdxs c, k l < smCut c then
            avgListFixed (fun d => avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (k l) l) d)
              (cellFixedPairs c) 0 else 0) := by
    intro k hk
    have hcongr : ∀ x : Idx → ℕ, (∀ j, j ∉ (cellFixedPairs c).map Prod.fst → x j = k j) →
        (if isFixedCell (smCut c) L4 L6 L7 L8 L9 x then avgK f x else 0) =
          (if ∀ p ∈ cellFixedPairs c, x p.1 = p.2 then
            (if ∀ l ∈ cellSmIdxs c, k l < smCut c then avgK f x else 0) else 0) := by
      intro x hx
      rw [hcond_eq]
      have hsm_eq : (∀ l ∈ cellSmIdxs c, x l < smCut c) ↔ (∀ l ∈ cellSmIdxs c, k l < smCut c) :=
        forall₂_congr fun l hl => by rw [hx l (fun h => hdisj l h l hl rfl)]
      rw [hsm_eq]; split_ifs <;> tauto
    rw [poisList_congr_off μ ((cellFixedPairs c).map Prod.fst) k hcongr]
    rw [poisList_fixed_pairs μ (cellFixedPairs c) hfix_nd _ k (fun p hp =>
      hk p.1 (fun hsm => hdisj p.1 (List.mem_map_of_mem hp) p.1 hsm rfl))]
    congr 1
    by_cases hsm : ∀ l ∈ cellSmIdxs c, k l < smCut c
    · rw [ite_eq_left hsm, ite_eq_left hsm]
      set k' : Idx → ℕ := k + fun l => match (cellFixedPairs c).find? (fun p => decide (p.1 = l)) with
        | some (_, j) => j | none => 0
      unfold avgK; rw [avgListFixed_eq_avgL]
      have havg_app : ∀ (A B : List Idx) (e : Multiset View),
          avgL (fun e' => avgL f B e') A e = avgL f (A ++ B) e := by
        intro A B; induction A with
        | nil => intro _; rfl
        | cons a A ih => intro e; simp only [List.cons_append, avgL]; congr 1; funext m; exact ih _
      rw [havg_app]
      have hms_eq : msOf k' =
          (((cellFixedPairs c).flatMap fun p => List.replicate p.2 p.1) ++
            ((cellSmIdxs c).flatMap fun l => List.replicate (k l) l) : Multiset Idx) := by
        ext l
        have hnd_a : (Finset.univ : Finset Idx).toList.Nodup := Finset.nodup_toList _
        unfold msOf
        rw [count_msOfList_nodup k' _ hnd_a l, ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ l))]
        have hcount_flat : ∀ (ps : List (Idx × ℕ)), (ps.map Prod.fst).Nodup →
            List.count l (ps.flatMap fun p => List.replicate p.2 p.1) =
              match ps.find? (fun p => decide (p.1 = l)) with | some (_, j) => j | none => 0 := by
          intro ps
          induction ps with
          | nil => intro _; simp
          | cons p ps ih =>
              intro hndp
              have hp_not : p.1 ∉ ps.map Prod.fst := (List.nodup_cons.1 hndp).1
              have hps_nd' : (ps.map Prod.fst).Nodup := (List.nodup_cons.1 hndp).2
              simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hps_nd', List.find?_cons]
              by_cases hpl : p.1 = l
              · subst hpl
                have hnone : ps.find? (fun q => decide (q.1 = p.1)) = none :=
                  List.find?_eq_none.2 fun q hq => by
                    simp only [decide_eq_true_eq]; exact fun he => hp_not (he ▸ List.mem_map_of_mem hq)
                simp [hnone]
              · have hne : (p.1 == l) = false := beq_eq_false_iff_ne.2 hpl
                simp [hpl, hne]
        have hcount_sm : ∀ (ls : List Idx), ls.Nodup →
            List.count l (ls.flatMap fun a => List.replicate (k a) a) =
              if l ∈ ls then k l else 0 := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons a ls ih =>
              intro hndl
              have ha_not : a ∉ ls := (List.nodup_cons.1 hndl).1
              have hls_nd' : ls.Nodup := (List.nodup_cons.1 hndl).2
              simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hls_nd', List.mem_cons]
              by_cases hal : l = a
              · subst hal; simp [ha_not]
              · have hne : (a == l) = false := beq_eq_false_iff_ne.2 (Ne.symm hal)
                simp [hal, hne]
        rw [Multiset.coe_count, List.count_append, hcount_flat _ hfix_nd, hcount_sm _ hsm_nd]
        simp only [k', Pi.add_apply]
        by_cases hlsm' : l ∈ cellSmIdxs c
        · rw [ite_eq_left hlsm', add_comm]
        · rw [ite_eq_right hlsm', hk l hlsm', zero_add, add_zero]
      rw [hms_eq, avgMs_coe]
    · rw [ite_eq_right hsm, ite_eq_right hsm]
  rw [poisList_congr_off μ (cellSmIdxs c) 0 (fun k hk => hinner k (fun l hl => hk l hl)),
    poisList_const_mul]
  have hcomm_fix : ∀ (ps : List (Idx × ℕ)) (G : Multiset View → (Idx → ℕ) → ℝ≥0∞) (d : Multiset View),
      poisList μ (cellSmIdxs c) (fun x => avgListFixed (fun e => G e x) ps d) 0 =
        avgListFixed (fun e => poisList μ (cellSmIdxs c) (G e) 0) ps d := by
    intro ps
    induction ps with
    | nil => intro G d; rfl
    | cons p ps ih =>
        intro G d; rcases p with ⟨l, n⟩
        simp only [avgListFixed]
        have hcomm_avgN : ∀ {U : Type} [Fintype U] [Nonempty U] (m : ℕ) (X : Multiset U)
            (H : Multiset U → (Idx → ℕ) → ℝ≥0∞),
            poisList μ (cellSmIdxs c) (fun x => avgN (fun Y => H Y x) m X) 0 =
              avgN (fun Y => poisList μ (cellSmIdxs c) (H Y) 0) m X := by
          intro U _ _ m; induction m with
          | zero => intro X H; rfl
          | succ m ihm =>
              intro X H; simp only [avgN]
              have hfa : ∀ (J : U → (Idx → ℕ) → ℝ≥0∞),
                  poisList μ (cellSmIdxs c) (fun x => freshAvg Finset.univ fun u => J u x) 0 =
                    freshAvg Finset.univ fun u => poisList μ (cellSmIdxs c) (J u) 0 := fun J => by
                unfold freshAvg; rw [poisList_const_mul]; congr 1
                have hS : ∀ (S : Finset U),
                    poisList μ (cellSmIdxs c) (fun x => ∑ u ∈ S, J u x) 0 =
                      ∑ u ∈ S, poisList μ (cellSmIdxs c) (J u) 0 := by
                  intro S; induction S using Finset.induction_on with
                  | empty => simp only [Finset.sum_empty]; exact poisList_const μ 0 _ 0
                  | insert u S hu ihS =>
                      have h' : (fun x => ∑ a ∈ insert u S, J a x) = fun x => J u x + ∑ a ∈ S, J a x :=
                        funext fun x => Finset.sum_insert hu
                      rw [h', poisList_add, ihS, Finset.sum_insert hu]
                exact hS Finset.univ
              rw [hfa]; congr 1; funext u; exact ihm (X + {u}) H
        rw [hcomm_avgN]
        congr 1; funext Xs; exact ih G (d + Xs.map (l, ·))
  have hpush_if : (fun x : Idx → ℕ => if ∀ l ∈ cellSmIdxs c, x l < smCut c then
      avgListFixed (fun d => avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) d)
        (cellFixedPairs c) 0 else 0) =
      fun x => avgListFixed (fun d => if ∀ l ∈ cellSmIdxs c, x l < smCut c then
        avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) d else 0) (cellFixedPairs c) 0 := by
    funext x
    by_cases h : ∀ l ∈ cellSmIdxs c, x l < smCut c
    · rw [ite_eq_left h]; congr 1; funext d; exact (ite_eq_left h).symm
    · rw [ite_eq_right h]
      have h0 : (fun d => if ∀ l ∈ cellSmIdxs c, x l < smCut c then
          avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) d else 0) = fun _ => 0 :=
        funext fun _ => ite_eq_right h
      rw [h0, avgListFixed_const]
  rw [hpush_if, hcomm_fix]
  have hsm_eval : (fun e : Multiset View => poisList μ (cellSmIdxs c) (fun x =>
      if ∀ l ∈ cellSmIdxs c, x l < smCut c then
        avgL f ((cellSmIdxs c).flatMap fun l => List.replicate (x l) l) e else 0) 0) =
      fun e => pSmK μ (smCut c) ^ (2 ^ subtreeHeight - cellSum c) * avgListSmK μ (smCut c) f (cellSmIdxs c) e :=
    funext fun e => by rw [poisList_small_avgL μ (smCut_pos c) f (cellSmIdxs c) hsm_nd 0 e (fun _ _ => rfl), hlsm]
  rw [hsm_eval, avgListFixed_const_mul]
  have hprod_eq : ((cellFixedPairs c).map fun p => poisW μ p.2).prod =
      poisW μ 4 ^ n4Of c * poisW μ 5 ^ c.2.1 * poisW μ 6 ^ c.2.2.1 * poisW μ 7 ^ c.2.2.2.1 * poisW μ 8 ^ c.2.2.2.2 := by
    unfold cellSum at hc
    unfold cellFixedPairs
    simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, List.map_const',
      List.prod_replicate, List.length_take, List.length_drop, hlen_a]
    have h4 : min (n4Of c) (2 ^ subtreeHeight) = n4Of c := by omega
    have h6 : min c.2.1 (2 ^ subtreeHeight - n4Of c) = c.2.1 := by omega
    have h7 : min c.2.2.1 (2 ^ subtreeHeight - (n4Of c + c.2.1)) = c.2.2.1 := by omega
    have h8 : min c.2.2.2.1 (2 ^ subtreeHeight - (n4Of c + c.2.1 + c.2.2.1)) = c.2.2.2.1 := by omega
    have h9 : min c.2.2.2.2 (2 ^ subtreeHeight - (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)) = c.2.2.2.2 := by omega
    rw [h4, h6, h7, h8, h9]
  rw [hprod_eq]; unfold cellExpect; ring

/-- Exact cell expectation identity for any index-symmetric functional `f`! -/
theorem poisIID_isCell_eq (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f) :
    poisIID μ (fun k => if isCell c k then avgK f k else 0) 0 =
      cellProb μ c * cellExpect μ c f := by
  have hsplit := cell_allIdx_split c hc
  have hnd : ((cellFixedPairs c).map Prod.fst ++ cellSmIdxs c).Nodup := by
    rw [hsplit]; unfold allIdx; exact Finset.nodup_toList _
  have hlen_a := allIdx_length
  unfold cellSum at hc
  let L4 := allIdx.take (n4Of c)
  let L6 := (allIdx.drop (n4Of c)).take c.2.1
  let L7 := (allIdx.drop (n4Of c + c.2.1)).take c.2.2.1
  let L8 := (allIdx.drop (n4Of c + c.2.1 + c.2.2.1)).take c.2.2.2.1
  let L9 := (allIdx.drop (n4Of c + c.2.1 + c.2.2.1 + c.2.2.2.1)).take c.2.2.2.2
  have hrew : (cellFixedPairs c).map Prod.fst = L4 ++ L6 ++ L7 ++ L8 ++ L9 := by
    unfold cellFixedPairs; simp only [List.map_append, List.map_map, Function.comp_def, Prod.fst, List.map_id']; rfl
  have hnd5 : (L4 ++ L6 ++ L7 ++ L8 ++ L9).Nodup := hrew ▸ (List.nodup_append.1 hnd).1
  have hnd4 := (List.nodup_append.1 hnd5).1
  have hnd3 := (List.nodup_append.1 hnd4).1
  have hnd2 := (List.nodup_append.1 hnd3).1
  have hndL4 := (List.nodup_append.1 hnd2).1
  have hndL6 := (List.nodup_append.1 hnd2).2.1
  have hndL7 := (List.nodup_append.1 hnd3).2.1
  have hndL8 := (List.nodup_append.1 hnd4).2.1
  have hndL9 := (List.nodup_append.1 hnd5).2.1
  have hd6 := (List.nodup_append.1 hnd2).2.2
  have hd7 := (List.nodup_append.1 hnd3).2.2
  have hd8 := (List.nodup_append.1 hnd4).2.2
  have hd9 := (List.nodup_append.1 hnd5).2.2
  let tCanon : Finset Idx × Finset Idx × Finset Idx × Finset Idx × Finset Idx :=
    (L4.toFinset, L6.toFinset, L7.toFinset, L8.toFinset, L9.toFinset)
  have htCanon_mem : tCanon ∈ cellTuples c := by
    unfold cellTuples
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_powersetCard]
    refine ⟨L4.toFinset, ⟨Finset.subset_univ _, by rw [List.toFinset_card_of_nodup hndL4]; simp [L4, hlen_a]; omega⟩,
      L6.toFinset, ⟨?_, by rw [List.toFinset_card_of_nodup hndL6]; simp [L6, hlen_a]; omega⟩,
      L7.toFinset, ⟨?_, by rw [List.toFinset_card_of_nodup hndL7]; simp [L7, hlen_a]; omega⟩,
      L8.toFinset, ⟨?_, by rw [List.toFinset_card_of_nodup hndL8]; simp [L8, hlen_a]; omega⟩,
      L9.toFinset, ⟨?_, by rw [List.toFinset_card_of_nodup hndL9]; simp [L9, hlen_a]; omega⟩,
      rfl⟩
    · intro l hl; rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, fun h4 => hd6 l (List.mem_toFinset.1 h4) l (List.mem_toFinset.1 hl) rfl⟩
    · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨Finset.mem_univ _, fun h4 => hd7 l (List.mem_append_left L6 (List.mem_toFinset.1 h4)) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h6 => hd7 l (List.mem_append_right L4 (List.mem_toFinset.1 h6)) l (List.mem_toFinset.1 hl) rfl⟩
    · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨⟨Finset.mem_univ _,
        fun h4 => hd8 l (List.mem_append_left L7 (List.mem_append_left L6 (List.mem_toFinset.1 h4))) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h6 => hd8 l (List.mem_append_left L7 (List.mem_append_right L4 (List.mem_toFinset.1 h6))) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h7 => hd8 l (List.mem_append_right _ (List.mem_toFinset.1 h7)) l (List.mem_toFinset.1 hl) rfl⟩
    · intro l hl; rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨⟨⟨Finset.mem_univ _,
        fun h4 => hd9 l (List.mem_append_left L8 (List.mem_append_left L7 (List.mem_append_left L6 (List.mem_toFinset.1 h4)))) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h6 => hd9 l (List.mem_append_left L8 (List.mem_append_left L7 (List.mem_append_right L4 (List.mem_toFinset.1 h6)))) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h7 => hd9 l (List.mem_append_left L8 (List.mem_append_right _ (List.mem_toFinset.1 h7))) l (List.mem_toFinset.1 hl) rfl⟩,
        fun h8 => hd9 l (List.mem_append_right _ (List.mem_toFinset.1 h8)) l (List.mem_toFinset.1 hl) rfl⟩
  have hfun : (fun k => if isCell c k then avgK f k else 0) =
      fun k => ∑ t ∈ cellTuples c, if isFixedCell (smCut c) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 k then avgK f k else 0 :=
    funext fun k => isCell_indicator_eq_sum c k (avgK f k)
  rw [hfun, poisIID_finset_sum]
  have hall_eq : ∀ t ∈ cellTuples c,
      poisIID μ (fun k => if isFixedCell (smCut c) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 k then avgK f k else 0) 0 =
        poisIID μ (fun k => if isFixedCell (smCut c) tCanon.1 tCanon.2.1 tCanon.2.2.1 tCanon.2.2.2.1 tCanon.2.2.2.2 k then avgK f k else 0) 0 := by
    intro t ht
    obtain ⟨σ, h4, h6, h7, h8, h9⟩ := exists_perm_of_cellTuples htCanon_mem ht
    rw [← poisIID_comp_perm μ σ.symm (fun k => if isFixedCell (smCut c) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 k then avgK f k else 0)]
    congr 1; funext k
    have hiff : isFixedCell (smCut c) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (k ∘ σ.symm) ↔
        isFixedCell (smCut c) tCanon.1 tCanon.2.1 tCanon.2.2.1 tCanon.2.2.2.1 tCanon.2.2.2.2 k := by
      unfold isFixedCell
      constructor
      · rintro ⟨a4, a6, a7, a8, a9, asm⟩
        refine ⟨fun l hl => by have := a4 (σ l) ((h4 l).1 hl); simpa using this,
          fun l hl => by have := a6 (σ l) ((h6 l).1 hl); simpa using this,
          fun l hl => by have := a7 (σ l) ((h7 l).1 hl); simpa using this,
          fun l hl => by have := a8 (σ l) ((h8 l).1 hl); simpa using this,
          fun l hl => by have := a9 (σ l) ((h9 l).1 hl); simpa using this,
          fun l n4 n6 n7 n8 n9 => by
            have := asm (σ l) (fun h => n4 ((h4 l).2 h)) (fun h => n6 ((h6 l).2 h)) (fun h => n7 ((h7 l).2 h))
              (fun h => n8 ((h8 l).2 h)) (fun h => n9 ((h9 l).2 h))
            simpa using this⟩
      · rintro ⟨a4, a6, a7, a8, a9, asm⟩
        refine ⟨fun l hl => a4 (σ.symm l) ((h4 (σ.symm l)).2 (by simpa using hl)),
          fun l hl => a6 (σ.symm l) ((h6 (σ.symm l)).2 (by simpa using hl)),
          fun l hl => a7 (σ.symm l) ((h7 (σ.symm l)).2 (by simpa using hl)),
          fun l hl => a8 (σ.symm l) ((h8 (σ.symm l)).2 (by simpa using hl)),
          fun l hl => a9 (σ.symm l) ((h9 (σ.symm l)).2 (by simpa using hl)),
          fun l n4 n6 n7 n8 n9 => asm (σ.symm l)
            (fun h => n4 (by have := (h4 (σ.symm l)).1 h; simpa using this))
            (fun h => n6 (by have := (h6 (σ.symm l)).1 h; simpa using this))
            (fun h => n7 (by have := (h7 (σ.symm l)).1 h; simpa using this))
            (fun h => n8 (by have := (h8 (σ.symm l)).1 h; simpa using this))
            (fun h => n9 (by have := (h9 (σ.symm l)).1 h; simpa using this))⟩
    rw [avgK_perm hf σ.symm k]
    by_cases h : isFixedCell (smCut c) tCanon.1 tCanon.2.1 tCanon.2.2.1 tCanon.2.2.2.1 tCanon.2.2.2.2 k
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
  rw [Finset.sum_congr rfl hall_eq, Finset.sum_const, nsmul_eq_mul, card_cellTuples,
    poisIID_isFixedCell_canon μ c hc f]
  unfold cellProb; ring

/-- Exact Poisson cell decomposition of `poisIID μ (avgK f) 0` over any list of pairwise-disjoint cells! -/
theorem poisIID_cell_decomp (μ : ℝ≥0) {f : Multiset View → ℝ≥0∞} (hf : IndexSymm f)
    (cells : List Cell) (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight)
    (hdisj : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ → ∀ k, ¬(isCell c₁ k ∧ isCell c₂ k)) :
    poisIID μ (avgK f) 0 =
      (∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c f) +
        poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) 0 := by
  classical
  have hdisj' : ∀ c₁ ∈ cells.toFinset, ∀ c₂ ∈ cells.toFinset, ∀ k, isCell c₁ k → isCell c₂ k → c₁ = c₂ :=
    fun c₁ h1 c₂ h2 k hk1 hk2 => by
      by_contra hne
      exact hdisj c₁ (List.mem_toFinset.1 h1) c₂ (List.mem_toFinset.1 h2) hne k ⟨hk1, hk2⟩
  have hpt : ∀ k, avgK f k =
      (∑ c ∈ cells.toFinset, if isCell c k then avgK f k else 0) +
        (if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) := by
    intro k
    by_cases hex : ∃ c ∈ cells.toFinset, isCell c k
    · obtain ⟨c0, hc0_mem, hc0⟩ := hex
      rw [ite_eq_right (by push Not; exact ⟨c0, hc0_mem, hc0⟩), add_zero]
      rw [Finset.sum_eq_single c0]
      · exact (ite_eq_left hc0).symm
      · intro c hc_m hne; exact ite_eq_right fun h => hne (hdisj' c hc_m c0 hc0_mem k h hc0)
      · intro h; exact absurd hc0_mem h
    · push Not at hex
      rw [ite_eq_left hex, Finset.sum_eq_zero (fun c hc' => ite_eq_right (hex c hc')), zero_add]
  have hfun : avgK f = fun k =>
      (∑ c ∈ cells.toFinset, if isCell c k then avgK f k else 0) +
        (if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) := funext hpt
  conv_lhs => rw [hfun]
  unfold poisIID
  rw [poisList_add]
  congr 1
  change poisIID μ (fun k => ∑ c ∈ cells.toFinset, if isCell c k then avgK f k else 0) 0 = _
  rw [poisIID_finset_sum]
  refine Finset.sum_congr rfl fun c hc' => poisIID_isCell_eq μ c (hc c (List.mem_toFinset.1 hc')) hf

/-- Exact `rest` probability = `1 - ∑ cellProb`. -/
theorem poisIID_rest_prob (μ : ℝ≥0) (cells : List Cell)
    (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight)
    (hdisj : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ → ∀ k, ¬(isCell c₁ k ∧ isCell c₂ k)) :
    (∑ c ∈ cells.toFinset, cellProb μ c) +
      poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then (1 : ℝ≥0∞) else 0) 0 = 1 := by
  have h1 := poisIID_cell_decomp μ (indexSymm_const 1) cells hc hdisj
  have havg1 : ∀ k, avgK (fun _ => (1 : ℝ≥0∞)) k = 1 := fun k => by
    unfold avgK
    have : ∀ e : Multiset Idx, avgMs (fun _ => (1 : ℝ≥0∞)) e = 1 := fun e => by
      induction e using Quot.inductionOn with
      | _ L =>
          change avgL (fun _ => (1 : ℝ≥0∞)) L 0 = 1
          have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => (1 : ℝ≥0∞)) A d = 1 := by
            intro A; induction A with
            | nil => intro _; rfl
            | cons _ A ih => intro d; simp only [avgL, ih]; exact freshAvg_const' 1
          exact hgen L 0
    exact this (msOf k)
  have hce1 : ∀ c, cellExpect μ c (fun _ => (1 : ℝ≥0∞)) = 1 := fun c => by
    unfold cellExpect
    have hsm1 : (fun d => avgListSmK μ (smCut c) (fun _ => (1 : ℝ≥0∞)) (cellSmIdxs c) d) = fun _ => 1 :=
      funext fun d => avgListSmK_const μ (smCut_pos c) 1 (cellSmIdxs c) d
    rw [hsm1]; exact avgListFixed_const 1 (cellFixedPairs c) 0
  simp_rw [havg1, hce1, mul_one] at h1
  rw [← h1]
  have h1f : avgK (fun _ => (1 : ℝ≥0∞)) = fun _ => 1 := funext havg1
  rw [h1f]; exact poisList_const μ 1 _ 0

/-- Exact `rest` bound for a bounded functional (`f ≤ B`). -/
theorem poisIID_rest_le_const (μ : ℝ≥0) {f : Multiset View → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : ∀ d, f d ≤ B) (cells : List Cell) (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight)
    (hdisj : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ → ∀ k, ¬(isCell c₁ k ∧ isCell c₂ k)) :
    poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      B * (1 - ∑ c ∈ cells.toFinset, cellProb μ c) := by
  have hrp := poisIID_rest_prob μ cells hc hdisj
  have hnt : (∑ c ∈ cells.toFinset, cellProb μ c) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hrp.le)
  have heq : poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then (1 : ℝ≥0∞) else 0) 0 =
      1 - ∑ c ∈ cells.toFinset, cellProb μ c :=
    ENNReal.eq_sub_of_add_eq hnt (by rw [add_comm]; exact hrp)
  rw [← heq]
  unfold poisIID; rw [← poisList_const_mul]
  refine poisList_mono μ (fun k => ?_) _ 0
  split_ifs
  · rw [mul_one]; exact avgMs_le_const hB (msOf k)
  · simp

/-- Exact `rest` bound for a linearly dominated functional (`f ≤ α * g`). -/
theorem poisIID_rest_le_linear (μ : ℝ≥0) {f g : Multiset View → ℝ≥0∞} {α : ℝ≥0∞}
    (hg : IndexSymm g) (hfg : ∀ d, f d ≤ α * g d)
    (cells : List Cell) (hc : ∀ c ∈ cells, cellSum c ≤ 2 ^ subtreeHeight)
    (hdisj : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ → ∀ k, ¬(isCell c₁ k ∧ isCell c₂ k))
    (hsum_nt : (∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c g) ≠ ⊤) :
    poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      α * (poisIID μ (avgK g) 0 - ∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c g) := by
  have hd := poisIID_cell_decomp μ hg cells hc hdisj
  have hrest_g : poisIID μ (fun k => if ∀ c ∈ cells.toFinset, ¬isCell c k then avgK g k else 0) 0 =
      poisIID μ (avgK g) 0 - ∑ c ∈ cells.toFinset, cellProb μ c * cellExpect μ c g :=
    ENNReal.eq_sub_of_add_eq hsum_nt (by rw [add_comm]; exact hd.symm)
  rw [← hrest_g]
  unfold poisIID; rw [← poisList_const_mul]
  refine poisList_mono μ (fun k => ?_) _ 0
  split_ifs
  · unfold avgK
    have hmono : ∀ e : Multiset Idx, avgMs f e ≤ α * avgMs g e := fun e => by
      induction e using Quot.inductionOn with
      | _ L =>
          change avgL f L 0 ≤ α * avgL g L 0
          have hgen : ∀ (A : List Idx) (d : Multiset View), avgL f A d ≤ α * avgL g A d := by
            intro A; induction A with
            | nil => intro d; exact hfg d
            | cons a A ih =>
                intro d; simp only [avgL]
                calc freshAvg Finset.univ (fun m => avgL f A (d + {(a, m)}))
                    ≤ freshAvg Finset.univ (fun m => α * avgL g A (d + {(a, m)})) :=
                      freshAvg_mono _ fun m _ => ih _
                  _ = α * freshAvg Finset.univ (fun m => avgL g A (d + {(a, m)})) := by
                      unfold freshAvg; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun _ _ => by ring
          exact hgen L 0
    exact hmono (msOf k)
  · simp

/-- Exact Poisson expectation of any sum of per-index mark functionals `∑ l, φ (marksAt l d)`! -/
theorem poisIID_sum_marks (μ : ℝ≥0) (φ : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    poisIID μ (avgK fun d => ∑ l : Idx, φ (marksAt l d)) 0 =
      ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * ∑' n, poisW μ n * avgN φ n 0 := by
  have havg_sum : ∀ (S : Finset Idx) (F : Idx → Multiset View → ℝ≥0∞) (k : Idx → ℕ),
      avgK (fun d => ∑ l ∈ S, F l d) k = ∑ l ∈ S, avgK (F l) k := by
    intro S F k
    unfold avgK
    induction (msOf k) using Quot.inductionOn with
    | _ L =>
        change avgL (fun d => ∑ l ∈ S, F l d) L 0 = ∑ l ∈ S, avgL (F l) L 0
        have hgen : ∀ (A : List Idx) (d : Multiset View),
            avgL (fun e => ∑ l ∈ S, F l e) A d = ∑ l ∈ S, avgL (F l) A d := by
          intro A; induction A with
          | nil => intro _; rfl
          | cons a A ih =>
              intro d; simp only [avgL, ih]
              unfold freshAvg; rw [Finset.sum_comm, Finset.mul_sum]
        exact hgen L 0
  have hfun : avgK (fun d => ∑ l : Idx, φ (marksAt l d)) =
      fun k => ∑ l : Idx, avgK (fun d => φ (marksAt l d)) k := funext (havg_sum Finset.univ _)
  rw [hfun, poisIID_finset_sum]
  have hone : ∀ l0 : Idx, poisIID μ (avgK fun d => φ (marksAt l0 d)) 0 =
      ∑' n, poisW μ n * avgN φ n 0 := by
    intro l0
    have havg1 : ∀ k : Idx → ℕ, avgK (fun d => φ (marksAt l0 d)) k = avgN φ (k l0) 0 := by
      intro k
      unfold avgK
      have hcnt : Multiset.count l0 (msOf k) = k l0 := by
        unfold msOf
        rw [count_msOfList_nodup k _ (Finset.nodup_toList _) l0,
          ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ l0))]
      have hgen : ∀ (L : List Idx) (d : Multiset View),
          avgL (fun e => φ (marksAt l0 e)) L d = avgN φ (L.count l0) (marksAt l0 d) := by
        intro L; induction L with
        | nil => intro d; simp [avgL, avgN]
        | cons a L ih =>
            intro d; simp only [avgL, ih, List.count_cons]
            by_cases hal : a = l0
            · subst hal
              have h1 : ∀ m : FTree → FLeaf, marksAt a (d + {(a, m)}) = marksAt a d + {m} := fun m => by
                have := marksAt_add_map_eq a a d {m}
                rw [Multiset.map_singleton, ite_eq_left rfl] at this; exact this
              simp only [beq_self_eq_true, ↓reduceIte, h1]
              have h2 : ∀ n X, freshAvg Finset.univ (fun m => avgN φ n (X + {m})) = avgN φ (n + 1) X :=
                fun _ _ => rfl
              exact h2 (List.count a L) (marksAt a d)
            · have h1 : ∀ m : FTree → FLeaf, marksAt l0 (d + {(a, m)}) = marksAt l0 d := fun m => by
                have := marksAt_add_map_eq l0 a d {m}
                rw [Multiset.map_singleton, ite_eq_right hal, add_zero] at this; exact this
              rw [beq_eq_false_iff_ne.2 hal, ite_eq_right Bool.false_ne_true, add_zero]
              simp only [h1, freshAvg_const']
      induction hk_eq : msOf k using Quot.inductionOn with
      | _ L =>
          change avgL (fun e => φ (marksAt l0 e)) L 0 = avgN φ (k l0) 0
          rw [hgen L 0, show marksAt l0 0 = 0 by simp [marksAt]]
          have : L.count l0 = k l0 := by
            rw [← hcnt, hk_eq]; exact (Multiset.coe_count l0 L).symm
          rw [this]
    rw [show avgK (fun d => φ (marksAt l0 d)) = fun k => avgN φ (k l0) 0 from funext havg1]
    have hnot : l0 ∉ (Finset.univ.erase l0).toList :=
      Finset.mem_toList.not.2 (Finset.notMem_erase l0 Finset.univ)
    have hperm : (Finset.univ : Finset Idx).toList.Perm (l0 :: (Finset.univ.erase l0).toList) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (List.nodup_cons.2 ⟨hnot, Finset.nodup_toList _⟩)).2 ?_
      intro a; simp only [Finset.mem_toList, Finset.mem_univ, List.mem_cons, Finset.mem_erase,
        and_true, true_iff]; exact eq_or_ne a l0
    unfold poisIID
    rw [poisList_perm μ hperm]
    simp only [poisList]
    have hconst : ∀ x : Idx → ℕ, (∀ j, j ∉ (Finset.univ.erase l0).toList → x j = 0) →
        pois μ l0 (fun y => avgN φ (y l0) 0) x = ∑' n, poisW μ n * avgN φ n 0 := by
      intro x hx
      have hxl : x l0 = 0 := hx l0 hnot
      unfold pois
      refine tsum_congr fun n => ?_
      change poisW μ n * avgN φ ((x + (Pi.single l0 n : Idx → ℕ)) l0) 0 = poisW μ n * avgN φ n 0
      rw [Pi.add_apply, hxl, zero_add, Pi.single_eq_same]
    rw [poisList_congr_off μ _ 0 hconst, poisList_const]
  simp_rw [hone]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end PoisCellDecomp

/-! ### Section 4: `bellmanDelta_ge_linear`, `excFn`, `bellmanUFn` splitting, and `hExtraRate_le` -/

section BellmanLinearAndSplit

attribute [local instance] Classical.propDecidable

variable [Params]

theorem one_sub_pow_le_mul (P : ℝ≥0∞) : ∀ x : ℕ, 1 - (1 - P) ^ x ≤ (x : ℝ≥0∞) * P
  | 0 => by simp
  | x + 1 => by
      have hih := one_sub_pow_le_mul P x
      have h1 : (1 - P) ^ (x + 1) ≤ 1 := pow_le_one' tsub_le_self _
      have h2 : (1 - P) ^ x ≤ 1 := pow_le_one' tsub_le_self _
      by_cases hP1 : 1 ≤ P
      · rw [tsub_eq_zero_of_le hP1, zero_pow (Nat.succ_ne_zero x), tsub_zero]
        calc (1 : ℝ≥0∞) ≤ ((x + 1 : ℕ) : ℝ≥0∞) * 1 := by simp
          _ ≤ ((x + 1 : ℕ) : ℝ≥0∞) * P := mul_le_mul_right hP1 _
      · have hPlt : P < 1 := lt_of_not_ge hP1
        have hP_nt : P ≠ ⊤ := ne_top_of_lt (hPlt.trans ENNReal.one_lt_top)
        have hstep : 1 - (1 - P) ^ (x + 1) = (1 - (1 - P) ^ x) + P * (1 - P) ^ x := by
          rw [pow_succ']
          exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self h2)) (by
            calc (1 - (1 - P) ^ x) + P * (1 - P) ^ x + (1 - P) * (1 - P) ^ x
                = (1 - (1 - P) ^ x) + (P + (1 - P)) * (1 - P) ^ x := by ring
              _ = (1 - (1 - P) ^ x) + (1 - P) ^ x := by rw [add_tsub_cancel_of_le hPlt.le, one_mul]
              _ = 1 := tsub_add_cancel_of_le h2)).symm
        rw [hstep, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add hih (mul_le_of_le_one_right' h2)

/-- Excess cover probability above `1 - budget 0 x`: `excFn x d = (1 - (1 - price d)^x) - (1 - budget 0 x)`. -/
noncomputable def excFn (x : ℕ) (d : Multiset View) : ℝ≥0∞ :=
  (1 - (1 - price d) ^ x) - (1 - budget 0 x)

theorem excFn_mono (x : ℕ) : Monotone' (excFn x) := fun d₁ d₂ hle =>
  tsub_le_tsub_right (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left (price_mono d₁ d₂ hle) 1) x) 1) _

theorem excFn_indexSymm (x : ℕ) : IndexSymm (excFn x) :=
  indexSymm_of_price_pair fun P _ => (1 - (1 - P) ^ x) - (1 - budget 0 x)

theorem excFn_le_one (x : ℕ) (d : Multiset View) : excFn x d ≤ 1 :=
  tsub_le_self.trans tsub_le_self

theorem excFn_le_x_mul_price (x : ℕ) (d : Multiset View) : excFn x d ≤ (x : ℝ≥0∞) * price d :=
  tsub_le_self.trans (one_sub_pow_le_mul (price d) x)

theorem onlyAFn_eq_add_excFn {x : ℕ} (hx : (x : ℝ) < spaceReal) (d : Multiset View) :
    onlyAFn x d = (1 - budget 0 x) + excFn x d := by
  unfold onlyAFn excFn bellmanA
  have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hx)
  have hP1 : (1 - price d) ^ x ≤ 1 := pow_le_one' tsub_le_self x
  by_cases hle : budget 0 x ≤ (1 - price d) ^ x
  · rw [min_eq_left hle, tsub_eq_zero_of_le (tsub_le_tsub_left hle 1), add_zero]
  · have hlt : (1 - price d) ^ x ≤ budget 0 x := le_of_not_ge hle
    rw [min_eq_right hlt, add_tsub_cancel_of_le (tsub_le_tsub_left hlt 1)]

theorem bellmanDelta_le_deltaCap (s_cap B_min P C : ℝ≥0∞) (r : ℕ) :
    bellmanDelta s_cap B_min r P C ≤ deltaCap B_min := by
  induction r with
  | zero => exact bot_le
  | succ r ih =>
      refine (bellmanDelta_step_le_enc s_cap B_min r P C).trans ?_
      have hnb_pos : ((neighborBound + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hnb_nt : ((neighborBound + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hB_eq : B_min = ((neighborBound + 1 : ℕ) : ℝ≥0∞) * deltaCap B_min := by
        unfold deltaCap; exact (ENNReal.mul_div_cancel hnb_pos hnb_nt).symm
      calc B_min * ν + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * bellmanDelta s_cap B_min r P C
          ≤ (((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * deltaCap B_min +
              (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * deltaCap B_min :=
            add_le_add (le_of_eq (by conv_lhs => rw [hB_eq]; exact mul_right_comm _ _ _)) (mul_le_mul_right ih _)
        _ = ((((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν)) * deltaCap B_min := by ring
        _ = deltaCap B_min := by rw [add_tsub_cancel_of_le neighborBound_succ_mul_nu_le_one, one_mul]

/-- Exact hinge-concave upper bound on `excFn x d`: if `budget 0 x ≤ (1 - b_star)^x`,
then `excFn x d ≤ budget 0 x * (1 - (1 - (price d - b_star) / (1 - b_star))^x)`. -/
theorem excFn_le_budget_hinge {x : ℕ} (hx : (x : ℝ) < spaceReal)
    {b_star : ℝ≥0∞} (hb1 : b_star < 1) (hB_le : budget 0 x ≤ (1 - b_star) ^ x) (d : Multiset View) :
    excFn x d ≤ budget 0 x * (1 - (1 - (price d - b_star) / (1 - b_star)) ^ x) := by
  have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hx)
  have hB_nt : budget 0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
  have h1b_pos : (1 : ℝ≥0∞) - b_star ≠ 0 := (tsub_pos_iff_lt.2 hb1).ne'
  have h1b_nt : (1 : ℝ≥0∞) - b_star ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hP_nt : price d ≠ ⊤ := price_ne_top d
  have hb_nt : b_star ≠ ⊤ := ne_top_of_lt (hb1.trans ENNReal.one_lt_top)
  unfold excFn
  by_cases hPb : price d ≤ b_star
  · have hle : budget 0 x ≤ (1 - price d) ^ x := hB_le.trans (pow_le_pow_left' (tsub_le_tsub_left hPb 1) x)
    rw [tsub_eq_zero_of_le (tsub_le_tsub_left hle 1)]; exact bot_le
  · have hbP : b_star ≤ price d := le_of_not_ge hPb
    have hsub_eq : (1 - (1 - price d) ^ x) - (1 - budget 0 x) = budget 0 x - (1 - price d) ^ x := by
      have h1 : (1 - price d) ^ x ≤ 1 := pow_le_one' tsub_le_self x
      by_cases hle : budget 0 x ≤ (1 - price d) ^ x
      · rw [tsub_eq_zero_of_le (tsub_le_tsub_left hle 1), tsub_eq_zero_of_le hle]
      · have hlt : (1 - price d) ^ x ≤ budget 0 x := le_of_not_ge hle
        symm
        refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self : 1 - budget 0 x ≤ 1)) ?_
        have hnt2 : (1 - price d) ^ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
        rw [← ENNReal.add_right_inj hnt2]
        calc (1 - price d) ^ x + (budget 0 x - (1 - price d) ^ x + (1 - budget 0 x))
            = ((1 - price d) ^ x + (budget 0 x - (1 - price d) ^ x)) + (1 - budget 0 x) := by ring
          _ = budget 0 x + (1 - budget 0 x) := by rw [add_tsub_cancel_of_le hlt]
          _ = 1 := add_tsub_cancel_of_le hB1
          _ = (1 - price d) ^ x + (1 - (1 - price d) ^ x) := (add_tsub_cancel_of_le h1).symm
    rw [hsub_eq]
    by_cases hP1 : 1 ≤ price d
    · have hge1 : 1 ≤ (price d - b_star) / (1 - b_star) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl h1b_pos) (Or.inl h1b_nt), one_mul]
        exact tsub_le_tsub_right hP1 b_star
      rw [tsub_eq_zero_of_le hge1]
      cases x with
      | zero => rw [pow_zero, tsub_eq_zero_of_le hB1]; exact bot_le
      | succ n =>
          rw [zero_pow (Nat.succ_ne_zero n), tsub_zero, mul_one]
          exact tsub_le_self
    · have hPlt : price d < 1 := lt_of_not_ge hP1
      have hs_le : (price d - b_star) / (1 - b_star) ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl h1b_pos) (Or.inl h1b_nt), one_mul]
        exact tsub_le_tsub_right hPlt.le b_star
      have hfac : (1 - b_star) * (1 - (price d - b_star) / (1 - b_star)) = 1 - price d := by
        rw [ENNReal.mul_sub (fun _ _ => h1b_nt), mul_one, ENNReal.mul_div_cancel h1b_pos h1b_nt]
        have h1 : (1 - price d) + (price d - b_star) = 1 - b_star := by
          refine ENNReal.eq_sub_of_add_eq hb_nt ?_
          calc (1 - price d) + (price d - b_star) + b_star = (1 - price d) + ((price d - b_star) + b_star) := by ring
            _ = (1 - price d) + price d := by rw [tsub_add_cancel_of_le hbP]
            _ = 1 := tsub_add_cancel_of_le hPlt.le
        exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hP_nt tsub_le_self) h1).symm
      have hpow : budget 0 x * (1 - (price d - b_star) / (1 - b_star)) ^ x ≤ (1 - price d) ^ x := by
        rw [← hfac, mul_pow]
        exact mul_le_mul_left hB_le _
      rw [ENNReal.mul_sub (fun _ _ => hB_nt), mul_one]
      exact tsub_le_tsub_left hpow (budget 0 x)

/-- Strictly sound, zero-subtraction 3-line linear lower bound on `bellmanDelta s_cap B_min x P C`! -/
theorem bellmanDelta_ge_linear {x : ℕ} (hx1 : 1 ≤ x) (hx : (x : ℝ) < spaceReal)
    {s_cap B_min P C P_lo w_lo Z0 r_eff expF : ℝ≥0∞}
    (hB_le : B_min ≤ budget 0 x)
    (hPw : P_lo + w_lo = 2 * ν)
    (_hw_pos : 0 < w_lo) (hw_nt : w_lo ≠ ⊤)
    (hZ0_cap : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * w_lo ≤ Z0)
    (hZ0_pos : 0 < Z0) (hZ0_nt : Z0 ≠ ⊤)
    (hr_cap : r_eff * B_min ≤ s_cap) (hr1 : r_eff ≤ 1)
    (hr_lt : 2 * ν - r_eff * ν < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal))
    (_hr_le2 : r_eff * ν ≤ 2 * ν)
    (hexp1 : expF ≤ 1)
    (hexp : expF ≤ 1 - (1 - (r_eff * ν * Z0) / w_lo) ^ (x - 1)) :
    B_min * (w_lo / Z0) * expF ≤
      bellmanDelta s_cap B_min x P C +
        B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
          (w_lo / Z0) * ((if 2 * ν < P + r_eff * ν then 1 else 0) + (if 1 < P + C then 1 else 0))) := by
  have hB1 : B_min ≤ 1 := hB_le.trans (budget_le_one 0 x (by simpa using hx))
  have hB_nt : B_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
  by_cases hB0 : B_min = 0
  · subst hB0; simp
  by_cases hx_eq1 : x = 1
  · subst hx_eq1
    have h0 : expF = 0 := le_antisymm (by simpa using hexp) bot_le
    rw [h0]; simp
  have hx2 : 2 ≤ x := by omega
  by_cases hbad1 : 2 * ν < P + r_eff * ν
  · rw [ite_eq_left hbad1]
    calc B_min * (w_lo / Z0) * expF
        = B_min * expF * ((w_lo / Z0) * 1) := by ring
      _ ≤ B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
            (w_lo / Z0) * (1 + if 1 < P + C then 1 else 0)) := by
          refine mul_le_mul_right ?_ _
          exact le_add_self.trans' (mul_le_mul_right le_self_add _)
      _ ≤ _ := le_add_self
  by_cases hbad2 : 1 < P + C
  · rw [ite_eq_left hbad2]
    calc B_min * (w_lo / Z0) * expF
        = B_min * expF * ((w_lo / Z0) * 1) := by ring
      _ ≤ B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
            (w_lo / Z0) * ((if 2 * ν < P + r_eff * ν then 1 else 0) + 1)) := by
          refine mul_le_mul_right ?_ _
          exact le_add_self.trans' (mul_le_mul_right le_add_self _)
      _ ≤ _ := le_add_self
  -- Good case: `P + r_eff * ν ≤ 2 * ν` and `P + C ≤ 1`!
  have hP_le : P + r_eff * ν ≤ 2 * ν := le_of_not_gt hbad1
  have hPC1 : P + C ≤ 1 := le_of_not_gt hbad2
  have hnu_nt : ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [nu_eq_one_div_space, ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl (by unfold space; simp)),
      one_mul]; unfold space; exact_mod_cast Nat.one_le_two_pow)
  have hP_lt : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal) := by
    have hP_le' : P ≤ 2 * ν - r_eff * ν := ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hr1) hnu_nt) hP_le
    exact lt_of_le_of_lt hP_le' hr_lt
  have hP_nt : P ≠ ⊤ := ne_top_of_lt (hP_lt.trans ENNReal.ofReal_lt_top)
  have hPC_nt : P + C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hPC1
  set M_bar : ℝ≥0∞ := B_min * (w_lo / Z0) with hM_bar
  set M_eff : ℝ≥0∞ := if P + C = 0 then M_bar else min M_bar (B_min * (2 * ν - P) / (P + C)) with hM_eff
  have hM_eff_le_bar : M_eff ≤ M_bar := by
    rw [hM_eff]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hM_bar_nt : M_bar ≠ ⊤ := ENNReal.mul_ne_top hB_nt (ENNReal.div_ne_top hw_nt hZ0_pos.ne')
  have hM_eff_nt : M_eff ≠ ⊤ := ne_top_of_le_ne_top hM_bar_nt hM_eff_le_bar
  -- Step A: `M_eff * expF ≤ bellmanDelta s_cap B_min x P C`!
  have hA : M_eff * expF ≤ bellmanDelta s_cap B_min x P C := by
    by_cases hM0 : M_eff = 0
    · rw [hM0, zero_mul]; exact bot_le
    have hM0_pos : 0 < M_eff := pos_iff_ne_zero.2 hM0
    have hM0_cap : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M_eff ≤ B_min := by
      calc ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M_eff
          ≤ ((neighborBound + 1 : ℕ) : ℝ≥0∞) * M_bar := mul_le_mul_right hM_eff_le_bar _
        _ = B_min * (((neighborBound + 1 : ℕ) : ℝ≥0∞) * w_lo / Z0) := by
              rw [hM_bar, ← mul_assoc, mul_comm _ B_min, mul_assoc, mul_div_assoc]
        _ ≤ B_min * (Z0 / Z0) := mul_le_mul_right (ENNReal.div_le_div_right hZ0_cap Z0) B_min
        _ = B_min := by rw [ENNReal.div_self hZ0_pos.ne' hZ0_nt, mul_one]
    have hZ_le : (B_min + M_eff) * P + M_eff * C ≤ B_min * (2 * ν) := by
      have h1 : M_eff * (P + C) ≤ B_min * (2 * ν - P) := by
        rw [hM_eff]; split_ifs with hPC0
        · rw [hPC0, mul_zero]; exact bot_le
        · calc min M_bar (B_min * (2 * ν - P) / (P + C)) * (P + C)
              ≤ (B_min * (2 * ν - P) / (P + C)) * (P + C) := mul_le_mul_left (min_le_right _ _) _
            _ = B_min * (2 * ν - P) := ENNReal.div_mul_cancel hPC0 hPC_nt
      have hP2nu : P ≤ 2 * ν := le_self_add.trans hP_le
      calc (B_min + M_eff) * P + M_eff * C
          = B_min * P + M_eff * (P + C) := by ring
        _ ≤ B_min * P + B_min * (2 * ν - P) := add_le_add le_rfl h1
        _ = B_min * (P + (2 * ν - P)) := by ring
        _ = B_min * (2 * ν) := by rw [add_tsub_cancel_of_le hP2nu]
    by_cases hα : r_eff * B_min * ν ≤ M_eff
    · have hα1 : (r_eff * B_min * ν) / M_eff ≤ 1 :=
        (ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hM_eff_nt)).2 (by simpa using hα)
      have hbd := bellmanDelta_ge_exp hx hB_le hM0_pos hM_eff_nt hM0_cap hr_cap hr1 hP_lt hP_le hZ_le hPC1 hα1 x hx1 le_rfl
      refine le_trans ?_ hbd
      refine mul_le_mul_right (hexp.trans (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left ?_ 1) (x - 1)) 1)) M_eff
      -- `(r_eff * ν * Z0) / w_lo = (r_eff * B_min * ν) / M_bar ≤ (r_eff * B_min * ν) / M_eff`
      have hbar_eq : (r_eff * B_min * ν) / M_bar = (r_eff * ν * Z0) / w_lo := by
        rw [hM_bar, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hB0) (Or.inl hB_nt),
          ENNReal.inv_div (Or.inl hZ0_nt) (Or.inl hZ0_pos.ne')]
        calc (B_min⁻¹ * (Z0 / w_lo)) * (r_eff * B_min * ν)
            = (B_min⁻¹ * B_min) * (r_eff * ν * (Z0 / w_lo)) := by ring
          _ = 1 * (r_eff * ν * (Z0 / w_lo)) := by rw [ENNReal.inv_mul_cancel hB0 hB_nt]
          _ = (r_eff * ν * Z0) / w_lo := by rw [one_mul, mul_div_assoc]
      rw [← hbar_eq]
      exact ENNReal.div_le_div_left hM_eff_le_bar _
    · -- `M_eff < r_eff * B_min * ν`: shrink `r_eff` to `r' := M_eff / (B_min * ν)`!
      have hlt : M_eff < r_eff * B_min * ν := lt_of_not_ge hα
      have hnu_pos : ν ≠ 0 := by
        rw [nu_eq_one_div_space]; exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, by unfold space; simp⟩
      have hBnu_pos : B_min * ν ≠ 0 := mul_ne_zero hB0 hnu_pos
      have hBnu_nt : B_min * ν ≠ ⊤ := ENNReal.mul_ne_top hB_nt hnu_nt
      set r' : ℝ≥0∞ := M_eff / (B_min * ν) with hr'
      have hr'_le : r' ≤ r_eff := by
        rw [hr', ENNReal.div_le_iff_le_mul (Or.inl hBnu_pos) (Or.inl hBnu_nt)]
        exact hlt.le.trans_eq (by ring)
      have hr'_mul : r' * B_min * ν = M_eff := by
        calc r' * B_min * ν = (M_eff / (B_min * ν)) * (B_min * ν) := by rw [hr']; ring
          _ = M_eff := ENNReal.div_mul_cancel hBnu_pos hBnu_nt
      have hα1' : (r' * B_min * ν) / M_eff = 1 := by rw [hr'_mul, ENNReal.div_self hM0 hM_eff_nt]
      have hbd := bellmanDelta_ge_exp hx hB_le hM0_pos hM_eff_nt hM0_cap
        ((mul_le_mul_left hr'_le B_min).trans hr_cap) (hr'_le.trans hr1) hP_lt
        ((add_le_add le_rfl (mul_le_mul_left hr'_le ν)).trans hP_le) hZ_le hPC1 hα1'.le x hx1 le_rfl
      rw [hα1', tsub_self, zero_pow (by omega : x - 1 ≠ 0), tsub_zero, mul_one] at hbd
      exact (mul_le_of_le_one_right' hexp1).trans hbd
  -- Step B: Pointwise algebraic lower bound `M_bar ≤ M_eff + B_min * ((P - P_lo) / Z0 + (w_lo / Z0^2) * ((P + C) - Z0))`!
  have hB : M_bar ≤ M_eff + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) := by
    rw [hM_eff]
    split_ifs with hPC0
    · exact le_self_add
    · by_cases hmin : M_bar ≤ B_min * (2 * ν - P) / (P + C)
      · rw [min_eq_left hmin]; exact le_self_add
      · rw [min_eq_right (le_of_not_ge hmin)]
        have hP2nu : P ≤ 2 * ν := le_self_add.trans hP_le
        have hw_tri : w_lo ≤ (2 * ν - P) + (P - P_lo) := by
          have hP_lo_nt : P_lo ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hnu_nt) (le_self_add.trans hPw.le)
          have hw_eq : w_lo = 2 * ν - P_lo := ENNReal.eq_sub_of_add_eq hP_lo_nt (by rw [add_comm]; exact hPw)
          by_cases hPP : P ≤ P_lo
          · rw [hw_eq]; exact (tsub_le_tsub_left hPP _).trans le_self_add
          · have hlt' : P_lo ≤ P := le_of_not_ge hPP
            have h1 : (2 * ν - P) + (P - P_lo) = 2 * ν - P_lo := by
              refine ENNReal.eq_sub_of_add_eq hP_lo_nt ?_
              calc (2 * ν - P) + (P - P_lo) + P_lo = (2 * ν - P) + ((P - P_lo) + P_lo) := by ring
                _ = (2 * ν - P) + P := by rw [tsub_add_cancel_of_le hlt']
                _ = 2 * ν := tsub_add_cancel_of_le hP2nu
            rw [h1, ← hw_eq]
        by_cases hZle : P + C ≤ Z0
        · -- Subcase 1: `P + C ≤ Z0`
          calc M_bar = B_min * (w_lo / Z0) := rfl
            _ ≤ B_min * (((2 * ν - P) + (P - P_lo)) / Z0) :=
                mul_le_mul_right (ENNReal.div_le_div_right hw_tri Z0) B_min
            _ = B_min * ((2 * ν - P) / Z0) + B_min * ((P - P_lo) / Z0) := by
                rw [ENNReal.add_div, mul_add]
            _ ≤ B_min * (2 * ν - P) / (P + C) + B_min * ((P - P_lo) / Z0) := by
                refine add_le_add ?_ le_rfl
                rw [← mul_div_assoc]; exact ENNReal.div_le_div_left hZle _
            _ ≤ B_min * (2 * ν - P) / (P + C) + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) :=
                add_le_add le_rfl (mul_le_mul_right le_self_add _)
        · -- Subcase 2: `Z0 < P + C`
          have hZlt : Z0 ≤ P + C := le_of_not_ge hZle
          have hZ2_pos : Z0 ^ 2 ≠ 0 := pow_ne_zero 2 hZ0_pos.ne'
          have hZ2_nt : Z0 ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hZ0_nt
          have hden_pos : Z0 ^ 2 * (P + C) ≠ 0 := mul_ne_zero hZ2_pos hPC0
          have hden_nt : Z0 ^ 2 * (P + C) ≠ ⊤ := ENNReal.mul_ne_top hZ2_nt hPC_nt
          have hmain : w_lo / Z0 ≤ (2 * ν - P) / (P + C) + (P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) := by
            rw [← ENNReal.mul_le_mul_iff_left hden_pos hden_nt]
            have hL : (w_lo / Z0) * (Z0 ^ 2 * (P + C)) = w_lo * Z0 * (P + C) := by
              calc (w_lo / Z0) * (Z0 ^ 2 * (P + C))
                  = ((w_lo / Z0) * Z0) * (Z0 * (P + C)) := by rw [sq]; ring
                _ = w_lo * Z0 * (P + C) := by rw [ENNReal.div_mul_cancel hZ0_pos.ne' hZ0_nt]; ring
            have hR1 : ((2 * ν - P) / (P + C)) * (Z0 ^ 2 * (P + C)) = (2 * ν - P) * Z0 ^ 2 := by
              calc ((2 * ν - P) / (P + C)) * (Z0 ^ 2 * (P + C))
                  = ((2 * ν - P) / (P + C) * (P + C)) * Z0 ^ 2 := by ring
                _ = (2 * ν - P) * Z0 ^ 2 := by rw [ENNReal.div_mul_cancel hPC0 hPC_nt]
            have hR2 : ((P - P_lo) / Z0) * (Z0 ^ 2 * (P + C)) = (P - P_lo) * Z0 * (P + C) := by
              calc ((P - P_lo) / Z0) * (Z0 ^ 2 * (P + C))
                  = (((P - P_lo) / Z0) * Z0) * (Z0 * (P + C)) := by rw [sq]; ring
                _ = (P - P_lo) * Z0 * (P + C) := by rw [ENNReal.div_mul_cancel hZ0_pos.ne' hZ0_nt]; ring
            have hR3 : ((w_lo / Z0 ^ 2) * ((P + C) - Z0)) * (Z0 ^ 2 * (P + C)) = w_lo * ((P + C) - Z0) * (P + C) := by
              calc ((w_lo / Z0 ^ 2) * ((P + C) - Z0)) * (Z0 ^ 2 * (P + C))
                  = ((w_lo / Z0 ^ 2) * Z0 ^ 2) * (((P + C) - Z0) * (P + C)) := by ring
                _ = w_lo * ((P + C) - Z0) * (P + C) := by rw [ENNReal.div_mul_cancel hZ2_pos hZ2_nt]; ring
            rw [hL, add_mul, add_mul, hR1, hR2, hR3]
            have hstep1 : w_lo * Z0 ^ 2 ≤ (2 * ν - P) * Z0 ^ 2 + (P - P_lo) * Z0 * (P + C) := by
              calc w_lo * Z0 ^ 2 ≤ ((2 * ν - P) + (P - P_lo)) * Z0 ^ 2 := mul_le_mul_left hw_tri _
                _ = (2 * ν - P) * Z0 ^ 2 + (P - P_lo) * Z0 * Z0 := by rw [add_mul, sq]; ring
                _ ≤ (2 * ν - P) * Z0 ^ 2 + (P - P_lo) * Z0 * (P + C) :=
                    add_le_add le_rfl (mul_le_mul_right hZlt _)
            have hstep2 : w_lo * Z0 * (P + C) ≤ w_lo * Z0 ^ 2 + w_lo * ((P + C) - Z0) * (P + C) := by
              calc w_lo * Z0 * (P + C)
                  = w_lo * Z0 * (Z0 + ((P + C) - Z0)) := by rw [add_tsub_cancel_of_le hZlt]
                _ = w_lo * Z0 ^ 2 + w_lo * ((P + C) - Z0) * Z0 := by rw [sq]; ring
                _ ≤ w_lo * Z0 ^ 2 + w_lo * ((P + C) - Z0) * (P + C) :=
                    add_le_add le_rfl (mul_le_mul_right hZlt _)
            exact hstep2.trans (add_le_add hstep1 le_rfl)
          calc M_bar = B_min * (w_lo / Z0) := rfl
            _ ≤ B_min * ((2 * ν - P) / (P + C) + (P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) :=
                mul_le_mul_right hmain B_min
            _ = B_min * (2 * ν - P) / (P + C) + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) := by
                rw [mul_add, mul_add, mul_div_assoc, add_assoc, ← mul_add]
  -- Combine Step A and Step B!
  calc B_min * (w_lo / Z0) * expF = M_bar * expF := rfl
    _ ≤ (M_eff + B_min * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0))) * expF :=
        mul_le_mul_left hB expF
    _ = M_eff * expF + B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0)) := by ring
    _ ≤ bellmanDelta s_cap B_min x P C +
          B_min * expF * ((P - P_lo) / Z0 + (w_lo / Z0 ^ 2) * ((P + C) - Z0) +
            (w_lo / Z0) * ((if 2 * ν < P + r_eff * ν then 1 else 0) + (if 1 < P + C then 1 else 0))) :=
        add_le_add hA (mul_le_mul_right le_self_add _)

/-- Capped-indicator upper bound on `hExtraRate`: when `P_1 < price d`, the first branch is still
bounded by `covCap + s_cap + 2 * deltaCap B_min` (instead of growing linearly with `price d`)! -/
theorem hExtraRate_le_capped {x Lmax : ℕ} {s_cap B_min P_1 : ℝ≥0∞}
    (hbr1_B : covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + 4 * ν) + s_cap + 2 * deltaCap B_min ≤
      wMinOf x * probeFactor x * budget 0 x)
    (hbr1_P : covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + 4 * ν) + s_cap + 2 * deltaCap B_min +
      wMinOf x * probeFactor x * (3 * (x : ℝ≥0∞) * ν) ≤ wMinOf x * probeFactor x)
    (hbr2_B : covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P_1 ≤
      wMinOf x * probeFactor x * budget 0 x)
    (hbr2_P : covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P_1 +
      wMinOf x * probeFactor x * ((x : ℝ≥0∞) * P_1) ≤ wMinOf x * probeFactor x)
    (hw1 : wMinOf x * probeFactor x ≤ 1)
    (d : Multiset View) :
    hExtraRate x Lmax s_cap B_min d ≤
      (x : ℝ≥0∞) * (price d - P_1) +
        (covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P_1) *
          (if P_1 < price d then 1 else 0) := by
  set w := wMinOf x * probeFactor x
  have hw_nt : w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw1
  set A1 := covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + 4 * ν) + s_cap + 2 * deltaCap B_min
  set A2 := covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P_1
  unfold hExtraRate
  refine max_le ?_ ?_
  · refine (tsub_eq_zero_of_le ?_).le.trans bot_le
    unfold bellmanA
    by_cases hle : budget 0 x ≤ (1 - 3 * ν) ^ x
    · rw [min_eq_left hle]; exact hbr1_B
    · rw [min_eq_right (le_of_not_ge hle)]
      have hpow : 1 ≤ (1 - 3 * ν) ^ x + 3 * (x : ℝ≥0∞) * ν := by
        have h := tsub_le_iff_left.1 (one_sub_pow_le_mul (3 * ν) x)
        calc (1 : ℝ≥0∞) ≤ (1 - 3 * ν) ^ x + (x : ℝ≥0∞) * (3 * ν) := h
          _ = (1 - 3 * ν) ^ x + 3 * (x : ℝ≥0∞) * ν := by ring
      have h : A1 + w * (3 * (x : ℝ≥0∞) * ν) ≤ w * (1 - 3 * ν) ^ x + w * (3 * (x : ℝ≥0∞) * ν) := by
        calc A1 + w * (3 * (x : ℝ≥0∞) * ν) ≤ w * 1 := by simpa [A1, w] using hbr1_P
          _ ≤ w * ((1 - 3 * ν) ^ x + 3 * (x : ℝ≥0∞) * ν) := mul_le_mul_right hpow w
          _ = w * (1 - 3 * ν) ^ x + w * (3 * (x : ℝ≥0∞) * ν) := mul_add _ _ _
      have hnt : w * (3 * (x : ℝ≥0∞) * ν) ≠ ⊤ := ne_top_of_le_ne_top hw_nt (le_add_self.trans hbr1_P)
      exact (ENNReal.add_le_add_iff_right hnt).1 h
  · refine tsub_le_iff_left.2 ?_
    have hL_le : covA x Lmax + (x : ℝ≥0∞) * covB d ≤ A2 + (x : ℝ≥0∞) * (price d - P_1) := by
      unfold covB
      calc covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + ν + price d)
          = covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * price d := by ring
        _ ≤ covA x Lmax + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * (P_1 + (price d - P_1)) :=
            add_le_add le_rfl (mul_le_mul_right le_add_tsub _)
        _ = A2 + (x : ℝ≥0∞) * (price d - P_1) := by dsimp only [A2]; ring
    refine hL_le.trans ?_
    unfold bellmanA
    by_cases hle : budget 0 x ≤ (1 - price d) ^ x
    · rw [min_eq_left hle]
      calc A2 + (x : ℝ≥0∞) * (price d - P_1)
          ≤ w * budget 0 x + (x : ℝ≥0∞) * (price d - P_1) := add_le_add hbr2_B le_rfl
        _ ≤ w * budget 0 x + ((x : ℝ≥0∞) * (price d - P_1) + A2 * (if P_1 < price d then 1 else 0)) :=
            add_le_add le_rfl le_self_add
    · rw [min_eq_right (le_of_not_ge hle)]
      have hpow : 1 ≤ (1 - price d) ^ x + (x : ℝ≥0∞) * price d :=
        tsub_le_iff_left.1 (one_sub_pow_le_mul (price d) x)
      have hkey : A2 ≤ w * (1 - price d) ^ x + A2 * (if P_1 < price d then 1 else 0) := by
        by_cases hPP : price d ≤ P_1
        · have h : A2 + w * ((x : ℝ≥0∞) * P_1) ≤
              w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * P_1) := by
            calc A2 + w * ((x : ℝ≥0∞) * P_1)
                ≤ w * 1 := by simpa [A2, w] using hbr2_P
              _ ≤ w * ((1 - price d) ^ x + (x : ℝ≥0∞) * price d) := mul_le_mul_right hpow w
              _ = w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * price d) := mul_add _ _ _
              _ ≤ w * (1 - price d) ^ x + w * ((x : ℝ≥0∞) * P_1) :=
                  add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right hPP _) w)
          have hnt : w * ((x : ℝ≥0∞) * P_1) ≠ ⊤ :=
            ne_top_of_le_ne_top hw_nt (le_add_self.trans hbr2_P)
          exact ((ENNReal.add_le_add_iff_right hnt).1 h).trans le_self_add
        · have hlt : P_1 < price d := lt_of_not_ge hPP
          rw [ite_eq_left hlt, mul_one]
          exact le_add_self
      calc A2 + (x : ℝ≥0∞) * (price d - P_1)
          ≤ (w * (1 - price d) ^ x + A2 * (if P_1 < price d then 1 else 0)) + (x : ℝ≥0∞) * (price d - P_1) :=
            add_le_add hkey le_rfl
        _ = w * (1 - price d) ^ x + ((x : ℝ≥0∞) * (price d - P_1) + A2 * (if P_1 < price d then 1 else 0)) := by ring

theorem sum_range_id_mul_two_le : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, k ≤ n * n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, mul_add]
      have ih := sum_range_id_mul_two_le n
      nlinarith

theorem sum_range_mul_rev_mul_six_le : ∀ n : ℕ, 6 * ∑ k ∈ Finset.range n, k * (n - 1 - k) ≤ n * n * n
  | 0 => by simp
  | n + 1 => by
      have hsplit : ∑ k ∈ Finset.range (n + 1), k * (n - k) =
          (∑ k ∈ Finset.range n, k * (n - 1 - k)) + ∑ k ∈ Finset.range n, k := by
        rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.1 hk
        have h1 : n - k = (n - 1 - k) + 1 := by omega
        rw [h1, mul_add, mul_one]
      have h1 := sum_range_mul_rev_mul_six_le n
      have h2 := sum_range_id_mul_two_le n
      simp only [Nat.add_sub_cancel]
      rw [hsplit, mul_add]
      nlinarith

/-- Pointwise per-threshold upper bound on `covFnW x Lmax d`:
for `price d ≤ T` uses the exact `∑ (x - 1 - k)` (`1/2`) and `∑ k * (x - 1 - k)` (`1/6`) averages,
and for `T < price d` uses `covFnW ≤ 1`! -/
theorem covFnW_le_of_thr (x Lmax : ℕ) (T : ℝ≥0∞) (d : Multiset View) :
    covFnW x Lmax d ≤
      ((2 : ℝ≥0∞)⁻¹ * covA x Lmax + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ((1 - landing) * ν + ν + T))) *
        ((x : ℝ≥0∞) * price d) + (if T < price d then 1 else 0) := by
  by_cases hT : price d ≤ T
  · by_cases hx0 : x = 0
    · subst hx0; unfold covFnW FCovW; simp
    have hx_ne0 : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx0
    have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h6_ne0 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
    have hsum1 : (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, ((x - 1 - k : ℕ) : ℝ≥0∞)) ≤
        (2 : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) := by
      rw [Finset.sum_range_reflect (fun k : ℕ => (k : ℝ≥0∞)) x]
      rw [show (2 : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) = (x : ℝ≥0∞) / 2 by rw [div_eq_mul_inv, mul_comm],
        ENNReal.le_div_iff_mul_le (Or.inl h2_ne0) (Or.inl ENNReal.ofNat_ne_top)]
      have hcast : 2 * (∑ k ∈ Finset.range x, (k : ℝ≥0∞)) ≤ (x : ℝ≥0∞) * (x : ℝ≥0∞) := by
        have h := Nat.cast_le (α := ℝ≥0∞).2 (sum_range_id_mul_two_le x); push_cast at h; exact h
      calc (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, (k : ℝ≥0∞)) * 2
          = (x : ℝ≥0∞)⁻¹ * (2 * ∑ k ∈ Finset.range x, (k : ℝ≥0∞)) := by ring
        _ ≤ (x : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞)) := mul_le_mul_right hcast _
        _ = (x : ℝ≥0∞) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hx_ne0 (ENNReal.natCast_ne_top x), one_mul]
    have hsum2 : (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) ≤
        (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞)) := by
      rw [show (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞)) = ((x : ℝ≥0∞) * (x : ℝ≥0∞)) / 6 by rw [div_eq_mul_inv, mul_comm],
        ENNReal.le_div_iff_mul_le (Or.inl h6_ne0) (Or.inl ENNReal.ofNat_ne_top)]
      have hcast : 6 * (∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) ≤
          (x : ℝ≥0∞) * (x : ℝ≥0∞) * (x : ℝ≥0∞) := by
        have h := Nat.cast_le (α := ℝ≥0∞).2 (sum_range_mul_rev_mul_six_le x)
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
        exact h
      calc (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * 6
          = (x : ℝ≥0∞)⁻¹ * (6 * ∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) := by ring
        _ ≤ (x : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞) * (x : ℝ≥0∞)) := mul_le_mul_right hcast _
        _ = (x : ℝ≥0∞) * (x : ℝ≥0∞) := by
            rw [mul_assoc (x : ℝ≥0∞), ← mul_assoc (x : ℝ≥0∞)⁻¹,
              ENNReal.inv_mul_cancel hx_ne0 (ENNReal.natCast_ne_top x), one_mul]
    have hpt : ∀ k ∈ Finset.range x,
        covW x Lmax k d * FCov (x - 1 - k) [] d ≤
          (covA x Lmax * ((x - 1 - k : ℕ) : ℝ≥0∞) +
            ((1 - landing) * ν + ν + T) * ((k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞))) * price d := fun k _ => by
      have hw : covW x Lmax k d ≤ covA x Lmax + (k : ℝ≥0∞) * ((1 - landing) * ν + ν + T) := by
        refine (min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
        unfold covB; exact add_le_add le_rfl hT
      have hf : FCov (x - 1 - k) [] d ≤ ((x - 1 - k : ℕ) : ℝ≥0∞) * price d := by
        unfold FCov SCov CoverAny; simp only [List.not_mem_nil, false_and, exists_false, ite_false, one_mul]
        exact one_sub_pow_le_mul (price d) (x - 1 - k)
      calc covW x Lmax k d * FCov (x - 1 - k) [] d
          ≤ (covA x Lmax + (k : ℝ≥0∞) * ((1 - landing) * ν + ν + T)) * (((x - 1 - k : ℕ) : ℝ≥0∞) * price d) :=
            mul_le_mul' hw hf
        _ = (covA x Lmax * ((x - 1 - k : ℕ) : ℝ≥0∞) +
              ((1 - landing) * ν + ν + T) * ((k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞))) * price d := by ring
    refine le_trans ?_ le_self_add
    unfold covFnW FCovW
    calc (x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x, covW x Lmax k d * FCov (x - 1 - k) [] d
        ≤ (x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x,
            (covA x Lmax * ((x - 1 - k : ℕ) : ℝ≥0∞) +
              ((1 - landing) * ν + ν + T) * ((k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞))) * price d :=
          mul_le_mul_right (Finset.sum_le_sum hpt) _
      _ = (covA x Lmax * ((x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x, ((x - 1 - k : ℕ) : ℝ≥0∞)) +
            ((1 - landing) * ν + ν + T) * ((x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞))) * price d := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ (covA x Lmax * ((2 : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞)) +
            ((1 - landing) * ν + ν + T) * ((6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞)))) * price d :=
          mul_le_mul_left (add_le_add (mul_le_mul_right hsum1 _) (mul_le_mul_right hsum2 _)) _
      _ = ((2 : ℝ≥0∞)⁻¹ * covA x Lmax + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ((1 - landing) * ν + ν + T))) *
            ((x : ℝ≥0∞) * price d) := by ring
  · have hlt : T < price d := lt_of_not_ge hT
    rw [ite_eq_left hlt]
    exact ((FCovW_monoP x Lmax x le_rfl).le_one [] d).trans le_add_self

/-- Single-level lower bound on `bellmanDelta` when `C = forsTrees * P` and `M0 = B_min / (neighborBound + 1)`:
eliminates `eP` and `eZ` variance loss completely! -/
theorem bellmanDelta_ge_sib_step {x : ℕ} (hx1 : 1 ≤ x) (hx : (x : ℝ) < spaceReal)
    {s_cap B_min P r_eff expF : ℝ≥0∞}
    (hB_le : B_min ≤ budget 0 x)
    (hr_cap : r_eff * B_min ≤ s_cap) (hr1 : r_eff ≤ 1)
    (hr_lt : 2 * ν - r_eff * ν < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal))
    (hr_sib : ((forsTrees + 1 : ℕ) : ℝ≥0∞) * (2 * ν - r_eff * ν) ≤
      ((neighborBound + 1 : ℕ) : ℝ≥0∞) * (r_eff * ν))
    (hPC_cap : ((forsTrees + 1 : ℕ) : ℝ≥0∞) * (2 * ν) ≤ 1)
    (_hexp1 : expF ≤ 1)
    (hexp : expF ≤ 1 - (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * (r_eff * ν)) ^ (x - 1))
    (hP_good : P ≤ 2 * ν - r_eff * ν) :
    (B_min / ((neighborBound + 1 : ℕ) : ℝ≥0∞)) * expF ≤
      bellmanDelta s_cap B_min x P ((forsTrees : ℝ≥0∞) * P) := by
  have hB1 : B_min ≤ 1 := hB_le.trans (budget_le_one 0 x (by simpa using hx))
  have hB_nt : B_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
  by_cases hB0 : B_min = 0
  · subst hB0; simp
  set K : ℝ≥0∞ := ((neighborBound + 1 : ℕ) : ℝ≥0∞) with hK
  have hK0 : K ≠ 0 := by simp [hK]
  have hKnt : K ≠ ⊤ := ENNReal.natCast_ne_top _
  set M0 : ℝ≥0∞ := B_min / K with hM0
  have hM0_pos : 0 < M0 := ENNReal.div_pos hB0 hKnt
  have hM0_nt : M0 ≠ ⊤ := ENNReal.div_ne_top hB_nt hK0
  have hKM0 : K * M0 = B_min := by rw [hM0, mul_comm, ENNReal.div_mul_cancel hK0 hKnt]
  have hnu_nt : ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [nu_eq_one_div_space, ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl (by unfold space; simp)),
      one_mul]; unfold space; exact_mod_cast Nat.one_le_two_pow)
  have hr_le2 : r_eff * ν ≤ 2 * ν := mul_le_mul_left (hr1.trans (by norm_num)) ν
  have hP_le : P + r_eff * ν ≤ 2 * ν := by
    calc P + r_eff * ν ≤ (2 * ν - r_eff * ν) + r_eff * ν := add_le_add hP_good le_rfl
      _ = 2 * ν := tsub_add_cancel_of_le hr_le2
  have hP_lt : P < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal) := lt_of_le_of_lt hP_good hr_lt
  have hPC_eq : P + (forsTrees : ℝ≥0∞) * P = ((forsTrees + 1 : ℕ) : ℝ≥0∞) * P := by
    push_cast; ring
  have hPC1 : P + (forsTrees : ℝ≥0∞) * P ≤ 1 := by
    rw [hPC_eq]
    exact (mul_le_mul_right (le_self_add.trans hP_le) _).trans hPC_cap
  have hZ_le : (B_min + M0) * P + M0 * ((forsTrees : ℝ≥0∞) * P) ≤ B_min * (2 * ν) := by
    have hstep : M0 * (((forsTrees + 1 : ℕ) : ℝ≥0∞) * P) ≤ B_min * (r_eff * ν) := by
      calc M0 * (((forsTrees + 1 : ℕ) : ℝ≥0∞) * P)
          ≤ M0 * (((forsTrees + 1 : ℕ) : ℝ≥0∞) * (2 * ν - r_eff * ν)) :=
            mul_le_mul_right (mul_le_mul_right hP_good _) M0
        _ ≤ M0 * (K * (r_eff * ν)) := mul_le_mul_right hr_sib M0
        _ = (K * M0) * (r_eff * ν) := by ring
        _ = B_min * (r_eff * ν) := by rw [hKM0]
    calc (B_min + M0) * P + M0 * ((forsTrees : ℝ≥0∞) * P)
        = B_min * P + M0 * (((forsTrees + 1 : ℕ) : ℝ≥0∞) * P) := by push_cast; ring_nf
      _ ≤ B_min * P + B_min * (r_eff * ν) := add_le_add le_rfl hstep
      _ = B_min * (P + r_eff * ν) := by ring
      _ ≤ B_min * (2 * ν) := mul_le_mul_right hP_le B_min
  have hα_eq : (r_eff * B_min * ν) / M0 = K * (r_eff * ν) := by
    calc (r_eff * B_min * ν) / M0
        = (r_eff * (K * M0) * ν) / M0 := by rw [hKM0]
      _ = (K * (r_eff * ν)) * M0 / M0 := by ring_nf
      _ = K * (r_eff * ν) := ENNReal.mul_div_cancel_right hM0_pos.ne' hM0_nt
  have hα1 : (r_eff * B_min * ν) / M0 ≤ 1 := by
    rw [hα_eq]
    calc K * (r_eff * ν) = r_eff * (K * ν) := by ring
      _ ≤ 1 * 1 := mul_le_mul' hr1 neighborBound_succ_mul_nu_le_one
      _ = 1 := one_mul 1
  have hbd := bellmanDelta_ge_exp hx hB_le hM0_pos hM0_nt hKM0.le hr_cap hr1 hP_lt hP_le hZ_le hPC1 hα1 x hx1 le_rfl
  rw [hα_eq] at hbd
  exact (mul_le_mul_right hexp M0).trans hbd

/-- Weighted bad-indicator sum for a monotone staircase of `(bad, expF)` levels. -/
noncomputable def stairSum (prev : ℝ≥0∞) : List (Prop × ℝ≥0∞) → ℝ≥0∞
  | [] => 0
  | (bad, e) :: rest =>
      (e - prev) * (if bad then (1 : ℝ≥0∞) else 0) + stairSum (max prev e) rest

/-- Final attained level of a monotone staircase. -/
noncomputable def stairEnd (prev : ℝ≥0∞) : List (Prop × ℝ≥0∞) → ℝ≥0∞
  | [] => prev
  | (_, e) :: rest => stairEnd (max prev e) rest

theorem stairEnd_le_add_stairSum (M0 D : ℝ≥0∞) :
    ∀ (prev : ℝ≥0∞) (levels : List (Prop × ℝ≥0∞)),
      (∀ p ∈ levels, ¬p.1 → M0 * p.2 ≤ D) →
      M0 * stairEnd prev levels ≤ max (M0 * prev) D + M0 * stairSum prev levels
  | prev, [], _ => by
      simp only [stairEnd, stairSum, mul_zero, add_zero]
      exact le_max_left _ _
  | prev, (bad, e) :: rest, hok => by
      simp only [stairEnd, stairSum]
      have hih := stairEnd_le_add_stairSum M0 D (max prev e) rest (fun p hp => hok p (List.mem_cons_of_mem _ hp))
      by_cases hbad : bad
      · rw [ite_eq_left hbad, mul_one, mul_add]
        have hmax : max (M0 * max prev e) D ≤ max (M0 * prev) D + M0 * (e - prev) := by
          refine max_le ?_ (le_trans (le_max_right _ _) le_self_add)
          have hstep : max prev e ≤ prev + (e - prev) := max_le le_self_add le_add_tsub
          calc M0 * max prev e ≤ M0 * (prev + (e - prev)) := mul_le_mul_right hstep M0
            _ = M0 * prev + M0 * (e - prev) := mul_add _ _ _
            _ ≤ max (M0 * prev) D + M0 * (e - prev) := add_le_add (le_max_left _ _) le_rfl
        calc M0 * stairEnd (max prev e) rest
            ≤ max (M0 * max prev e) D + M0 * stairSum (max prev e) rest := hih
          _ ≤ (max (M0 * prev) D + M0 * (e - prev)) + M0 * stairSum (max prev e) rest :=
              add_le_add hmax le_rfl
          _ = max (M0 * prev) D + (M0 * (e - prev) + M0 * stairSum (max prev e) rest) := by ring
      · rw [ite_eq_right hbad, mul_zero, zero_add]
        have hMe : M0 * e ≤ D := hok (bad, e) (List.mem_cons_self ..) hbad
        have hmax : max (M0 * max prev e) D ≤ max (M0 * prev) D := by
          refine max_le ?_ (le_max_right _ _)
          rcases le_total prev e with hle | hge
          · rw [max_eq_right hle]; exact hMe.trans (le_max_right _ _)
          · rw [max_eq_left hge]; exact le_max_left _ _
        exact hih.trans (add_le_add hmax le_rfl)

end BellmanLinearAndSplit

/-! ### Section 5: Moments (`yZ`), Quadratic MGF, Antitone ClassLaw, and Cell Chernoff Bounds -/

section CellChernoff

attribute [local instance] Classical.propDecidable

variable [Params]

/-- Combined per-index mark value `yZ Ms := yM Ms + yNU Ms`. -/
noncomputable def yZ (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ := yM Ms + yNU Ms

theorem avgN_yM_mul_yN (n : ℕ) :
    avgN (fun Ms => yM Ms * yNU Ms) n 0 =
      (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) := by
  have h1 : (fun Ms => yM Ms * yNU Ms) =
      fun Ms => ∑ κ : FTree, ∏ κ' : FTree, (φF (Ms.map fun m => m κ') * nearFactorU κ κ' (Ms.map fun m => m κ')) := by
    funext Ms; unfold yM yNU; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ => (Finset.prod_mul_distrib).symm
  rw [h1, avgN_sum_finU]
  have hterm : ∀ κ : FTree, avgN (fun (Ms : Multiset (FTree → FLeaf)) => ∏ κ' : FTree, (φF (Ms.map fun m => m κ') * nearFactorU κ κ' (Ms.map fun m => m κ'))) n 0 =
      ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) := by
    intro κ
    rw [avgN_prod_coords (fun κ' Xs => φF Xs * nearFactorU κ κ' Xs) n 0]
    simp only [Multiset.map_zero]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
    have hself : avgN (fun Xs => φF Xs * nearFactorU κ κ Xs) n 0 = ENNReal.ofReal (Ψ1R n) := by
      have : (fun Xs => φF Xs * nearFactorU κ κ Xs) = φF := funext fun Xs => by rw [nearFactorU_self, mul_one]
      rw [this, avgN_φF]
    have hother : ∀ κ' ∈ Finset.univ.erase κ, avgN (fun Xs => φF Xs * nearFactorU κ κ' Xs) n 0 = ENNReal.ofReal (Ψ2R n) := by
      intro κ' hκ'
      have : (fun Xs => φF Xs * nearFactorU κ κ' Xs) = fun Xs => φF Xs ^ 2 :=
        funext fun Xs => by rw [nearFactorU_of_ne (Finset.ne_of_mem_erase hκ'), sq]
      rw [this, avgN_φF_sq]
    rw [hself, Finset.prod_congr rfl hother, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_ftree]
  rw [Finset.sum_congr rfl fun κ _ => hterm κ, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul, mul_assoc]

theorem avgN_yN_sq (n : ℕ) (_hk2 : 2 ≤ forsTrees) :
    avgN (fun Ms => yNU Ms ^ 2) n 0 =
      (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
        ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
          ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
  have hsq : (fun Ms => yNU Ms ^ 2) =
      fun Ms => ∑ κ₁ : FTree, ∑ κ₂ : FTree,
        ∏ κ' : FTree, (nearFactorU κ₁ κ' (Ms.map fun m => m κ') * nearFactorU κ₂ κ' (Ms.map fun m => m κ')) := by
    funext Ms; unfold yNU; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ₂ _ => (Finset.prod_mul_distrib).symm
  rw [hsq, avgN_sum_finU]
  have hinner : ∀ κ₁ : FTree,
      avgN (fun (Ms : Multiset (FTree → FLeaf)) => ∑ κ₂ : FTree, ∏ κ' : FTree,
          (nearFactorU κ₁ κ' (Ms.map fun m => m κ') * nearFactorU κ₂ κ' (Ms.map fun m => m κ'))) n 0 =
        ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
          ((forsTrees - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
    intro κ₁
    rw [avgN_sum_finU, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ κ₁)]
    congr 1
    · rw [avgN_prod_coords (fun κ' Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₁ κ' Xs) n 0]
      simp only [Multiset.map_zero]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁)]
      have hself : avgN (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₁ κ₁ Xs) n 0 = 1 := by
        have : (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₁ κ₁ Xs) = fun _ => 1 :=
          funext fun Xs => by rw [nearFactorU_self, mul_one]
        rw [this, avgN_const]
      have hother : ∀ κ' ∈ Finset.univ.erase κ₁,
          avgN (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₁ κ' Xs) n 0 = ENNReal.ofReal (Ψ2R n) := by
        intro κ' hκ'
        have : (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₁ κ' Xs) = fun Xs => φF Xs ^ 2 :=
          funext fun Xs => by rw [nearFactorU_of_ne (Finset.ne_of_mem_erase hκ'), sq]
        rw [this, avgN_φF_sq]
      rw [hself, one_mul, Finset.prod_congr rfl hother, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_ftree]
    · have hne_term : ∀ κ₂ ∈ Finset.univ.erase κ₁,
          avgN (fun (Ms : Multiset (FTree → FLeaf)) => ∏ κ' : FTree, (nearFactorU κ₁ κ' (Ms.map fun m => m κ') * nearFactorU κ₂ κ' (Ms.map fun m => m κ'))) n 0 =
            ENNReal.ofReal (Ψ1R n) ^ 2 * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
        intro κ₂ hκ₂
        have hne12 : κ₂ ≠ κ₁ := Finset.ne_of_mem_erase hκ₂
        rw [avgN_prod_coords (fun κ' Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₂ κ' Xs) n 0]
        simp only [Multiset.map_zero]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₁),
          ← Finset.mul_prod_erase (Finset.univ.erase κ₁) _ hκ₂]
        have h1 : avgN (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₂ κ₁ Xs) n 0 = ENNReal.ofReal (Ψ1R n) := by
          have : (fun Xs => nearFactorU κ₁ κ₁ Xs * nearFactorU κ₂ κ₁ Xs) = φF :=
            funext fun Xs => by rw [nearFactorU_self, one_mul, nearFactorU_of_ne hne12.symm]
          rw [this, avgN_φF]
        have h2 : avgN (fun Xs => nearFactorU κ₁ κ₂ Xs * nearFactorU κ₂ κ₂ Xs) n 0 = ENNReal.ofReal (Ψ1R n) := by
          have : (fun Xs => nearFactorU κ₁ κ₂ Xs * nearFactorU κ₂ κ₂ Xs) = φF :=
            funext fun Xs => by rw [nearFactorU_self, mul_one, nearFactorU_of_ne hne12]
          rw [this, avgN_φF]
        have h3 : ∀ κ' ∈ (Finset.univ.erase κ₁).erase κ₂,
            avgN (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₂ κ' Xs) n 0 = ENNReal.ofReal (Ψ2R n) := by
          intro κ' hκ'
          have hne2 : κ' ≠ κ₂ := Finset.ne_of_mem_erase hκ'
          have hne1 : κ' ≠ κ₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hκ')
          have : (fun Xs => nearFactorU κ₁ κ' Xs * nearFactorU κ₂ κ' Xs) = fun Xs => φF Xs ^ 2 :=
            funext fun Xs => by rw [nearFactorU_of_ne hne1, nearFactorU_of_ne hne2, sq]
          rw [this, avgN_φF_sq]
        rw [h1, h2, Finset.prod_congr rfl h3, Finset.prod_const,
          Finset.card_erase_of_mem hκ₂, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, card_ftree, Nat.sub_sub]
        ring
      rw [Finset.sum_congr rfl hne_term, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_ftree, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun κ₁ _ => hinner κ₁, Finset.sum_const, Finset.card_univ, card_ftree,
    nsmul_eq_mul, mul_add, Nat.cast_mul]; ring

theorem avgN_yZ (n : ℕ) :
    avgN yZ n 0 = ENNReal.ofReal (Ψ1R n) ^ forsTrees +
      (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ (forsTrees - 1) := by
  unfold yZ
  rw [avgN_add, avgN_yM, avgN_yNU, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul]

theorem avgN_yZ_sq (n : ℕ) (hk2 : 2 ≤ forsTrees) :
    avgN (fun Ms => yZ Ms ^ 2) n 0 =
      ENNReal.ofReal (Ψ2R n) ^ forsTrees +
        2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
        (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
        ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
          ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2) := by
  have hexp : (fun Ms => yZ Ms ^ 2) = fun Ms => yM Ms ^ 2 + 2 * (yM Ms * yNU Ms) + yNU Ms ^ 2 := by
    funext Ms; unfold yZ; ring
  rw [hexp, avgN_add, avgN_add, avgN_const_mul, avgN_yM_sq, avgN_yM_mul_yN, avgN_yN_sq n hk2]
  ring

theorem yN_toReal_le_card (Ms : Multiset (FTree → FLeaf)) :
    (yNU Ms).toReal ≤ (forsTrees : ℝ) * ((Ms.card : ℝ) / leavesR) ^ (forsTrees - 1) := by
  have h1 : yNU Ms ≤ ∑ _κ : FTree, (ENNReal.ofReal ((Ms.card : ℝ) / leavesR)) ^ (forsTrees - 1) := by
    unfold yNU
    refine Finset.sum_le_sum fun κ _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ), nearFactorU_self, one_mul]
    calc ∏ κ' ∈ Finset.univ.erase κ, nearFactorU κ κ' (Ms.map fun m => m κ')
        ≤ ∏ _κ' ∈ Finset.univ.erase κ, ENNReal.ofReal ((Ms.card : ℝ) / leavesR) := by
          refine Finset.prod_le_prod fun κ' hκ' => ?_
          rw [nearFactorU_of_ne (Finset.ne_of_mem_erase hκ')]
          have hnt : φF (Ms.map fun m => m κ') ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (φF_le_one _)
          rw [← ENNReal.ofReal_toReal hnt, φF_toReal]
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ leavesR_pos.le)
          have := distinctD_le_card (Ms.map fun m => m κ')
          rw [Multiset.card_map] at this; exact_mod_cast this
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_ftree]
  have h2 : ∑ _κ : FTree, (ENNReal.ofReal ((Ms.card : ℝ) / leavesR)) ^ (forsTrees - 1) =
      ENNReal.ofReal ((forsTrees : ℝ) * ((Ms.card : ℝ) / leavesR) ^ (forsTrees - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) leavesR_pos.le)]
  rw [h2] at h1
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (div_nonneg (Nat.cast_nonneg _) leavesR_pos.le) _)) h1

theorem yZ_toReal_le_card (Ms : Multiset (FTree → FLeaf)) :
    (yZ Ms).toReal ≤ ((Ms.card : ℝ) / leavesR) ^ forsTrees +
      (forsTrees : ℝ) * ((Ms.card : ℝ) / leavesR) ^ (forsTrees - 1) := by
  unfold yZ
  have hM : yM Ms ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Ms)
  have hN : yNU Ms ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Ms)
  rw [ENNReal.toReal_add hM hN]
  exact add_le_add (yM_toReal_le_card Ms) (yN_toReal_le_card Ms)

/-- Pointwise quadratic upper bound for `exp(t * Y)` on `[0, M]` (`t ≥ 0, M > 0`). -/
theorem exp_le_quad_pos {t Y M : ℝ} (ht : 0 ≤ t) (hY0 : 0 ≤ Y) (hYM : Y ≤ M) (hM : 0 < M) :
    Real.exp (t * Y) ≤ 1 + t * Y + ((Real.exp (t * M) - 1 - t * M) / M ^ 2) * Y ^ 2 := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hY0' : Y = 0
  · subst hY0'; simp
  have hYpos : 0 < Y := lt_of_le_of_ne hY0 (Ne.symm hY0')
  -- Equivalently `(exp(t*Y) - 1 - t*Y) / (t*Y)^2 ≤ (exp(t*M) - 1 - t*M) / (t*M)^2`!
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → (Real.exp a - 1 - a) / a ^ 2 ≤ (Real.exp b - 1 - b) / b ^ 2 := by
    intro a b ha hab
    -- Show `f(u) = (exp u - 1 - u) / u^2` is monotone on `(0, ∞)` via `monotoneOn_of_deriv_nonneg`!
    have hnum_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ (u - 2) * Real.exp u + u + 2 := by
      intro u hu
      have hg1 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ (x - 1) * Real.exp x + 1 := by
        intro x hx
        have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun z => (z - 1) * Real.exp z + 1) (y * Real.exp y) y :=
          fun y _ => by
            have := ((hasDerivAt_id y).sub_const 1).mul (Real.hasDerivAt_exp y)
            simpa [sub_mul, one_mul, add_sub_cancel] using this.add_const 1
        have hmon : MonotoneOn (fun z => (z - 1) * Real.exp z + 1) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
            (fun y hy => (hd y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hy' : 0 < y := by rwa [interior_Ici] at hy
              rw [(hd y (Set.mem_Ici.2 hy'.le)).deriv]; positivity)
        have h0 := hmon (Set.mem_Ici.2 le_rfl) hx hx
        simpa using h0
      have hd2 : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun z => (z - 2) * Real.exp z + z + 2) ((y - 1) * Real.exp y + 1) y :=
        fun y _ => by
          have := ((((hasDerivAt_id' y).sub_const 2).mul (Real.hasDerivAt_exp y)).add (hasDerivAt_id' y)).add_const 2
          convert this using 1; ring
      have hmon2 : MonotoneOn (fun z => (z - 2) * Real.exp z + z + 2) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun y hy => (hd2 y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hd2 y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            have hy' : 0 < y := by rwa [interior_Ici] at hy
            rw [(hd2 y (Set.mem_Ici.2 hy'.le)).deriv]; exact hg1 y hy'.le)
      have h0 := hmon2 (Set.mem_Ici.2 le_rfl) hu hu
      simpa using h0
    have hdf : ∀ y ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun u => (Real.exp u - 1 - u) / u ^ 2) (((y - 2) * Real.exp y + y + 2) / y ^ 3) y := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_gt hy
      have hd1 : HasDerivAt (fun u => Real.exp u - 1 - u) (Real.exp y - 1) y :=
        ((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)
      have hd2 : HasDerivAt (fun u => u ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y)
      convert hd1.div hd2 (pow_ne_zero 2 hy0) using 1
      field_simp [hy0]; ring
    have hmonf : MonotoneOn (fun u => (Real.exp u - 1 - u) / u ^ 2) (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun y hy => (hdf y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hdf y (by simpa using hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hy' : 0 < y := by simpa using hy
          rw [(hdf y hy').deriv]
          exact div_nonneg (hnum_nn y hy'.le) (pow_nonneg hy'.le 3))
    exact hmonf ha (lt_of_lt_of_le ha hab) hab
  have h1 := hmono (t * Y) (t * M) (mul_pos htpos hYpos) (mul_le_mul_of_nonneg_left hYM ht)
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  have hY2 : 0 < Y ^ 2 := sq_pos_of_pos hYpos
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have h2 : (Real.exp (t * Y) - 1 - t * Y) / Y ^ 2 ≤ (Real.exp (t * M) - 1 - t * M) / M ^ 2 := by
    have h1' : (Real.exp (t * Y) - 1 - t * Y) / Y ^ 2 / t ^ 2 ≤ (Real.exp (t * M) - 1 - t * M) / M ^ 2 / t ^ 2 := by
      simpa [mul_pow, div_div, mul_comm] using h1
    exact (div_le_div_iff_of_pos_right ht2).1 h1'
  have h3 := (div_le_iff₀ hY2).1 h2
  linarith

/-- Pointwise quadratic upper bound for `exp(-z)` (`z ≥ 0`): `exp(-z) ≤ 1 - z + z^2 / 2`! -/
theorem exp_neg_le_quad {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (-1 + y + Real.exp (-y)) y := fun y _ => by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y) using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-y)) y := by
      have hcomp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-y) * (-1)) y :=
        HasDerivAt.comp y (Real.hasDerivAt_exp (-y)) (hasDerivAt_neg y)
      convert hcomp using 1; ring
    convert (h1.add h2).sub h3 using 1; ring
  have hmon : MonotoneOn (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : 0 < y := by rwa [interior_Ici] at hy
        rw [(hd y (Set.mem_Ici.2 hy'.le)).deriv]
        have := Real.add_one_le_exp (-y); linarith)
  have h0 := hmon (Set.mem_Ici.2 le_rfl) hz hz
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Antitone ClassLaw bound for `n ≥ 2` (exact on `v = 0, w < T`, bounded by `F 0` elsewhere)! -/
theorem avgN_classLaw_antitone (k a n T : ℕ) (hk : forsTrees = k) (ha : forsHeight = a) (hn : 2 ≤ n)
    (hT : T ≤ k) (F : ℝ → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hFa : Antitone F) :
    avgN (fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))) n 0 ≤
      ENNReal.ofReal ((((List.range T).map fun w =>
          (lawWt k a n w 0 : ℝ) * F (κE.toReal * (lawY k n w 0 : ℝ) / (2 ^ a : ℝ) ^ k)).sum +
        (((2 ^ a) ^ (n * k) - ((List.range T).map fun w => lawWt k a n w 0).sum : ℕ) : ℝ) * F 0) /
        ((2 ^ a : ℝ) ^ (n * k))) := by
  subst hk ha
  have hn1 : 1 ≤ n := by omega
  set L : ℝ := (2 : ℝ) ^ forsHeight with hL
  have hL0 : 0 < L := by positivity
  let repA : ℕ → ℕ → ℝ := fun w v =>
    if w < T ∧ v = 0 then κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees else 0
  -- Pointwise upper bound using `clsPsi`!
  have hpt : ∀ Ms : Multiset (FTree → FLeaf), Ms.card = n →
      ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) ≤
        ∑ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset,
          ENNReal.ofReal (F (repA t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) := by
    intro Ms hMs
    have hD : ∀ κ, distinctD (Ms.map fun m => m κ) ≤ n := fun κ => by
      have := distinctD_le_card (Ms.map fun m => m κ); rwa [Multiset.card_map, hMs] at this
    set t := Finset.univ.filter fun κ => distinctD (Ms.map fun m => m κ) ≠ n
    set t2 := Finset.univ.filter fun κ =>
      distinctD (Ms.map fun m => m κ) ≠ n ∧ distinctD (Ms.map fun m => m κ) ≠ n - 1
    have ht2 : t2 ⊆ t := fun κ h => by
      simp only [t, t2, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.1
    have hprod : ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) = 1 := by
      refine Finset.prod_eq_one fun κ _ => ?_
      unfold clsPsi
      by_cases h2 : κ ∈ t2
      · rw [ite_eq_left h2]
        simp only [t2, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        unfold clsI2; exact ite_eq_left h2
      · rw [ite_eq_right h2]
        by_cases h1 : κ ∈ t
        · rw [ite_eq_left h1]
          simp only [t, t2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          unfold clsI1; exact ite_eq_left (by by_contra h; exact h2 ⟨h1, h⟩)
        · rw [ite_eq_right h1]
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1
          unfold clsI0; exact ite_eq_left h1
    have hF : F (κE.toReal * (yM Ms).toReal) ≤ F (repA t.card t2.card) := by
      apply hFa
      dsimp only [repA]
      split_ifs with hcond
      · rcases hcond with ⟨_, hv0⟩
        have ht2_empty : t2 = ∅ := Finset.card_eq_zero.1 hv0
        have heq_d : ∀ κ : FTree, distinctD (Ms.map fun m => m κ) = if κ ∈ t then n - 1 else n := by
          intro κ
          by_cases h1 : κ ∈ t
          · rw [ite_eq_left h1]
            have hnot2 : κ ∉ t2 := by rw [ht2_empty]; exact Finset.notMem_empty κ
            simp only [t, t2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hnot2
            by_contra hne; exact hnot2 ⟨h1, hne⟩
          · rw [ite_eq_right h1]
            simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1; exact h1
        have hY : lawY forsTrees n t.card 0 = ∏ κ : FTree, (if κ ∈ t then n - 1 else n) := by
          have := prod_three (M := ℕ) t ∅ (Finset.empty_subset t) n (n - 1) (n - 2)
          simp only [Finset.notMem_empty, ↓reduceIte, Finset.card_empty, pow_zero, one_mul, tsub_zero,
            card_ftree] at this
          rw [this, lawY]; simp; ring
        have hy : (yM Ms).toReal = (lawY forsTrees n t.card 0 : ℝ) / L ^ forsTrees := by
          unfold yM; rw [ENNReal.toReal_prod]
          calc ∏ κ, (φF (Ms.map fun m => m κ)).toReal
              = ∏ κ, ((distinctD (Ms.map fun m => m κ) : ℝ) / L) :=
                Finset.prod_congr rfl fun κ _ => by rw [φF_toReal, leavesR]
            _ = ∏ κ, (((if κ ∈ t then n - 1 else n : ℕ) : ℝ) / L) :=
                Finset.prod_congr rfl fun κ _ => by rw [heq_d κ]
            _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, card_ftree, hY, Nat.cast_prod]
        rw [hy, mul_div_assoc]
      · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))
        ≤ ENNReal.ofReal (F (repA t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ) := by
          rw [hprod, mul_one]; exact ENNReal.ofReal_le_ofReal hF
      _ ≤ ∑ t2' ∈ t.powerset, ENNReal.ofReal (F (repA t.card t2'.card)) *
            ∏ κ, clsPsi n t t2' κ (Ms.map fun m => m κ) :=
          Finset.single_le_sum (f := fun t2' => ENNReal.ofReal (F (repA t.card t2'.card)) *
            ∏ κ, clsPsi n t t2' κ (Ms.map fun m => m κ)) (fun _ _ => bot_le) (Finset.mem_powerset.2 ht2)
      _ ≤ _ :=
          Finset.single_le_sum (f := fun t' => ∑ t2' ∈ t'.powerset, ENNReal.ofReal (F (repA t'.card t2'.card)) *
            ∏ κ, clsPsi n t' t2' κ (Ms.map fun m => m κ)) (fun _ _ => bot_le)
            (Finset.mem_powerset.2 (Finset.subset_univ t))
  have h1 : avgN (fun Ms : Multiset (FTree → FLeaf) => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal))) n 0 ≤
      avgN (fun Ms : Multiset (FTree → FLeaf) => ∑ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset,
        ENNReal.ofReal (F (repA t.card t2.card)) * ∏ κ, clsPsi n t t2 κ (Ms.map fun m => m κ)) n 0 :=
    avgN_mono_card n 0 fun X hX => hpt X (by rw [hX, Multiset.card_zero, add_zero])
  refine h1.trans (le_of_eq ?_)
  simp only [avgN_finset_sum, avgN_const_mul, avgN_prod_coords, Multiset.map_zero]
  have hpsi : ∀ (t t2 : Finset FTree) (κ : FTree), avgN (clsPsi n t t2 κ) n 0 =
      if κ ∈ t2 then (lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n else if κ ∈ t then
        (lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n else (lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n := by
    intro t t2 κ; unfold clsPsi; split_ifs
    · exact avgN_clsI2 n hn1
    · exact avgN_clsI1 n hn1
    · exact avgN_clsI0 n
  simp only [hpsi]
  set G : ℕ → ℕ → ℝ≥0∞ := fun w v => ENNReal.ofReal (F (repA w v)) *
    (((lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ v * ((lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ (w - v) *
      ((lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n) ^ (forsTrees - w)) with hG
  have e0 : ∀ t ∈ (Finset.univ : Finset FTree).powerset, ∑ t2 ∈ t.powerset, ENNReal.ofReal (F (repA t.card t2.card)) *
      ∏ κ, (if κ ∈ t2 then (lawW2 forsHeight n : ℝ≥0∞) * leafInv ^ n else if κ ∈ t then
        (lawW1 forsHeight n : ℝ≥0∞) * leafInv ^ n else (lawW0 forsHeight n : ℝ≥0∞) * leafInv ^ n) =
      ∑ v ∈ Finset.range (t.card + 1), t.card.choose v • G t.card v := by
    intro t _
    rw [← Finset.sum_powerset_apply_card (G t.card)]
    refine Finset.sum_congr rfl fun t2 ht2 => ?_
    rw [prod_three t t2 (Finset.mem_powerset.1 ht2), card_ftree]
  rw [Finset.sum_congr rfl e0,
    Finset.sum_powerset_apply_card (fun w => ∑ v ∈ Finset.range (w + 1), w.choose v • G w v),
    Finset.card_univ, card_ftree]
  have hp : ∀ w v, v ≤ w → w ≤ forsTrees → forsTrees.choose w • (w.choose v • G w v) =
      (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F (repA w v)) := by
    intro w v hvw hwk
    have e : (leafInv ^ n) ^ v * (leafInv ^ n) ^ (w - v) * (leafInv ^ n) ^ (forsTrees - w) =
        leafInv ^ (n * forsTrees) := by
      rw [← pow_add, ← pow_add, ← pow_mul]; congr 2; omega
    rw [hG, lawWt, chooseF_eq _ _ hwk, chooseF_eq _ _ hvw, ← e]
    simp only [nsmul_eq_mul, mul_pow]; push_cast; ring
  have hsum : ∀ w ∈ Finset.range (forsTrees + 1), forsTrees.choose w • ∑ v ∈ Finset.range (w + 1), w.choose v • G w v =
      ∑ v ∈ Finset.range (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
        ENNReal.ofReal (F (repA w v)) := by
    intro w hw; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v hv => hp w v (by have := Finset.mem_range.1 hv; omega)
      (by have := Finset.mem_range.1 hw; omega)
  rw [Finset.sum_congr rfl hsum]
  -- Split into `(w < T, v = 0)` and everything else (where `repA w v = 0`)!
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : T ≤ forsTrees + 1)]
  have hsplit_v : ∀ w ∈ Finset.range T,
      ∑ v ∈ Finset.range (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
          ENNReal.ofReal (F (repA w v)) =
        (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
            ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) +
          (∑ v ∈ Finset.Ico 1 (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞)) *
            leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0) := by
    intro w hw
    have hwT : w < T := Finset.mem_range.1 hw
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ w + 1), Finset.sum_range_one]
    congr 1
    · dsimp only [repA]; rw [ite_eq_left ⟨hwT, rfl⟩]
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : v ≠ 0 := by have := (Finset.mem_Ico.1 hv).1; omega
      dsimp only [repA]; rw [ite_eq_right (fun h => hv0 h.2)]
  rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib, add_assoc]
  have hover : (∑ w ∈ Finset.range T, (∑ v ∈ Finset.Ico 1 (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞)) *
          leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0)) +
        (∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1),
          (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F (repA w v))) =
      (((2 ^ forsHeight) ^ (n * forsTrees) - ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum : ℕ) : ℝ≥0∞) *
        leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0) := by
    have hhi : ∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1),
        (lawWt forsTrees forsHeight n w v : ℝ≥0∞) * leafInv ^ (n * forsTrees) * ENNReal.ofReal (F (repA w v)) =
        (∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1), (lawWt forsTrees forsHeight n w v : ℝ≥0∞)) *
          leafInv ^ (n * forsTrees) * ENNReal.ofReal (F 0) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hwT : ¬ w < T := by have := (Finset.mem_Ico.1 hw).1; omega
      dsimp only [repA]; rw [ite_eq_right (fun h => hwT h.1)]
    rw [hhi, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul]
    congr 2
    have htot := lawWt_total forsTrees n hn1
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : T ≤ forsTrees + 1)] at htot
    have hsplitN : ∑ w ∈ Finset.range T, ∑ v ∈ Finset.range (w + 1), lawWt forsTrees forsHeight n w v =
        (∑ w ∈ Finset.range T, lawWt forsTrees forsHeight n w 0) +
          ∑ w ∈ Finset.range T, ∑ v ∈ Finset.Ico 1 (w + 1), lawWt forsTrees forsHeight n w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ w + 1), Finset.sum_range_one]
    have hlist : ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum =
        ∑ w ∈ Finset.range T, lawWt forsTrees forsHeight n w 0 := by
      rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    have hnat : (∑ w ∈ Finset.range T, ∑ v ∈ Finset.Ico 1 (w + 1), lawWt forsTrees forsHeight n w v) +
        (∑ w ∈ Finset.Ico T (forsTrees + 1), ∑ v ∈ Finset.range (w + 1), lawWt forsTrees forsHeight n w v) =
        (2 ^ forsHeight) ^ (n * forsTrees) - ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum := by
      rw [hlist]; omega
    rw [← hnat]; push_cast; rfl
  rw [hover]
  have hLi : leafInv ^ (n * forsTrees) = ENNReal.ofReal (1 / L ^ (n * forsTrees)) := by
    rw [leafInv, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div, ← ENNReal.inv_pow,
      ENNReal.ofReal_pow hL0.le, hL, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    push_cast; rfl
  have hsum_eq : ∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) * leafInv ^ (n * forsTrees) *
        ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) =
      ENNReal.ofReal ((((List.range T).map fun w =>
        (lawWt forsTrees forsHeight n w 0 : ℝ) * F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)).sum) /
        L ^ (n * forsTrees)) := by
    rw [hLi]
    have h1' : ∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) *
          ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) =
        ENNReal.ofReal (∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ) *
          F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hF0 _))]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) * ENNReal.ofReal (1 / L ^ (n * forsTrees)) *
            ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees))
        = (∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ≥0∞) *
            ENNReal.ofReal (F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees))) *
            ENNReal.ofReal (1 / L ^ (n * forsTrees)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ENNReal.ofReal ((∑ w ∈ Finset.range T, (lawWt forsTrees forsHeight n w 0 : ℝ) *
            F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)) * (1 / L ^ (n * forsTrees))) := by
          rw [h1', ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hF0 _))]
      _ = _ := by
          congr 1; rw [mul_one_div, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  have hsum_nn : 0 ≤ ((List.range T).map fun w =>
      (lawWt forsTrees forsHeight n w 0 : ℝ) * F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / L ^ forsTrees)).sum /
      L ^ (n * forsTrees) :=
    div_nonneg (List.sum_nonneg fun x hx => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx; exact mul_nonneg (Nat.cast_nonneg _) (hF0 _)) (by positivity)
  have hrem_nn : 0 ≤ (((2 ^ forsHeight) ^ (n * forsTrees) -
      ((List.range T).map fun w => lawWt forsTrees forsHeight n w 0).sum : ℕ) : ℝ) *
      (1 / L ^ (n * forsTrees)) * F 0 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hF0 0)
  rw [hsum_eq, hLi, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (by positivity)),
    ← ENNReal.ofReal_add hsum_nn hrem_nn]
  congr 1; ring

/-- Positive-tail Chernoff hinge bound on `cellExpect μ c (fun d => (∑ l, ψ (marksAt l d)) - thr)`. -/
theorem cellExpect_hinge_pos (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (ψ : Multiset (FTree → FLeaf) → ℝ≥0∞) (hψ_nt : ∀ Xs, ψ Xs ≠ ⊤)
    {t : ℝ} (ht : 0 < t) {thr : ℝ} (hthr : 0 ≤ thr) :
    cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) ≤
      ENNReal.ofReal (Real.exp (-t * thr - 1) / t) *
        (avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 4 0 ^ n4Of c *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 5 0 ^ c.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 6 0 ^ c.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 7 0 ^ c.2.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 8 0 ^ c.2.2.2.2 *
         smAvgK μ (smCut c) (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
  rw [← cellExpect_prod_marks μ c hc (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))),
    ← cellExpect_const_mul]
  refine cellExpect_mono μ c fun d => ?_
  have hsum_nt : (∑ l : Idx, ψ (marksAt l d)) ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => hψ_nt _
  have hprod_eq : ∏ l : Idx, ENNReal.ofReal (Real.exp (t * (ψ (marksAt l d)).toReal)) =
      ENNReal.ofReal (Real.exp (t * (∑ l : Idx, ψ (marksAt l d)).toReal)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Finset.mul_sum, ENNReal.toReal_sum (fun l _ => hψ_nt _)]
  rw [hprod_eq, ← ENNReal.ofReal_mul (by positivity)]
  conv_lhs => rw [← ENNReal.ofReal_toReal hsum_nt, ← ENNReal.ofReal_sub _ hthr]
  refine ENNReal.ofReal_le_ofReal ?_
  set y := (∑ l : Idx, ψ (marksAt l d)).toReal
  have h1 := Real.add_one_le_exp (t * (y - thr) - 1)
  have h2 : t * (y - thr) ≤ Real.exp (t * (y - thr) - 1) := by linarith
  have h3 : y - thr ≤ Real.exp (t * (y - thr) - 1) / t := (le_div_iff₀ ht).2 (by linarith)
  have h4 : Real.exp (-t * thr - 1) / t * Real.exp (t * y) = Real.exp (t * (y - thr) - 1) / t := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  rw [h4]; exact h3

/-- Positive-tail Chernoff probability bound on `cellExpect μ c (fun d => if thr < ∑ l, ψ (marksAt l d) then 1 else 0)`. -/
theorem cellExpect_prob_pos (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (ψ : Multiset (FTree → FLeaf) → ℝ≥0∞) (hψ_nt : ∀ Xs, ψ Xs ≠ ⊤)
    {t : ℝ} (ht : 0 < t) {thr : ℝ} (hthr : 0 ≤ thr) :
    cellExpect μ c (fun d => if ENNReal.ofReal thr < ∑ l : Idx, ψ (marksAt l d) then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-t * thr)) *
        (avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 4 0 ^ n4Of c *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 5 0 ^ c.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 6 0 ^ c.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 7 0 ^ c.2.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) 8 0 ^ c.2.2.2.2 *
         smAvgK μ (smCut c) (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
  rw [← cellExpect_prod_marks μ c hc (fun Xs => ENNReal.ofReal (Real.exp (t * (ψ Xs).toReal))),
    ← cellExpect_const_mul]
  refine cellExpect_mono μ c fun d => ?_
  have hsum_nt : (∑ l : Idx, ψ (marksAt l d)) ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => hψ_nt _
  have hprod_eq : ∏ l : Idx, ENNReal.ofReal (Real.exp (t * (ψ (marksAt l d)).toReal)) =
      ENNReal.ofReal (Real.exp (t * (∑ l : Idx, ψ (marksAt l d)).toReal)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Finset.mul_sum, ENNReal.toReal_sum (fun l _ => hψ_nt _)]
  rw [hprod_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  split_ifs with hlt
  · rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hltR : thr < (∑ l : Idx, ψ (marksAt l d)).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hthr hsum_nt).1 hlt
    exact Real.one_le_exp (by nlinarith)
  · exact bot_le

/-- Negative-tail Chernoff hinge bound on `cellExpect μ c (fun d => (∑ l, ψ (marksAt l d)) - thr)`
via `(Y - thr)_+ ≤ (E[Y] - thr) + E[(thr - Y)_+]`! -/
theorem cellExpect_hinge_neg (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (ψ : Multiset (FTree → FLeaf) → ℝ≥0∞) (hψ_nt : ∀ Xs, ψ Xs ≠ ⊤)
    {t : ℝ} (ht : 0 < t) {thr : ℝ} (_hthr : 0 ≤ thr) :
    cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) ≤
      (cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) +
        ENNReal.ofReal (Real.exp (t * thr - 1) / t) *
          (avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 4 0 ^ n4Of c *
           avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 5 0 ^ c.2.1 *
           avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 6 0 ^ c.2.2.1 *
           avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 7 0 ^ c.2.2.2.1 *
           avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 8 0 ^ c.2.2.2.2 *
           smAvgK μ (smCut c) (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
  have hneg : cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) ≤
      ENNReal.ofReal (Real.exp (t * thr - 1) / t) *
        (avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 4 0 ^ n4Of c *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 5 0 ^ c.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 6 0 ^ c.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 7 0 ^ c.2.2.2.1 *
         avgN (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) 8 0 ^ c.2.2.2.2 *
         smAvgK μ (smCut c) (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))) ^ (2 ^ subtreeHeight - cellSum c)) := by
    rw [← cellExpect_prod_marks μ c hc (fun Xs => ENNReal.ofReal (Real.exp (-t * (ψ Xs).toReal))),
      ← cellExpect_const_mul]
    refine cellExpect_mono μ c fun d => ?_
    have hsum_nt : (∑ l : Idx, ψ (marksAt l d)) ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => hψ_nt _
    have hprod_eq : ∏ l : Idx, ENNReal.ofReal (Real.exp (-t * (ψ (marksAt l d)).toReal)) =
        ENNReal.ofReal (Real.exp (-t * (∑ l : Idx, ψ (marksAt l d)).toReal)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
        ← Finset.mul_sum, ENNReal.toReal_sum (fun l _ => hψ_nt _)]
    rw [hprod_eq, ← ENNReal.ofReal_mul (by positivity)]
    conv_lhs => rw [← ENNReal.ofReal_toReal hsum_nt, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    set y := (∑ l : Idx, ψ (marksAt l d)).toReal
    have h1 := Real.add_one_le_exp (t * (thr - y) - 1)
    have h2 : thr - y ≤ Real.exp (t * (thr - y) - 1) / t := (le_div_iff₀ ht).2 (by linarith)
    have h3 : Real.exp (t * thr - 1) / t * Real.exp (-t * y) = Real.exp (t * (thr - y) - 1) / t := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    rw [h3]; exact h2
  -- Pointwise identity: `(Y - thr) + thr = Y + (thr - Y)`!
  have hid : cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) + ENNReal.ofReal thr =
      cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) +
        cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) := by
    conv_lhs => arg 2; rw [← cellExpect_const μ c (ENNReal.ofReal thr)]
    rw [← cellExpect_add, ← cellExpect_add]
    congr 1; funext d
    by_cases hle : ENNReal.ofReal thr ≤ ∑ l : Idx, ψ (marksAt l d)
    · rw [tsub_add_cancel_of_le hle, tsub_eq_zero_of_le hle, add_zero]
    · have hlt := le_of_not_ge hle
      rw [tsub_eq_zero_of_le hlt, zero_add, add_tsub_cancel_of_le hlt]
  have h1 : cellExpect μ c (fun d => (∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) ≤
      (cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) +
        cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) := by
    refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top : ENNReal.ofReal thr ≠ ⊤)).1 ?_
    rw [hid]
    calc cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) +
            cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d))
        ≤ ((cellExpect μ c (fun d => ∑ l : Idx, ψ (marksAt l d)) - ENNReal.ofReal thr) + ENNReal.ofReal thr) +
            cellExpect μ c (fun d => ENNReal.ofReal thr - ∑ l : Idx, ψ (marksAt l d)) :=
          add_le_add le_tsub_add le_rfl
      _ = _ := by ring
  exact h1.trans (add_le_add le_rfl hneg)

end CellChernoff

/-! ### Section 6: `ClassLaw` n=5 cell splitting and exact Multinomial `n ≥ 6` + `priceCap5` decomposition -/

section Round2Tools

variable [Params]

/-- `avgListFixed` over an appended list factors sequentially. -/
theorem avgListFixed_append (f : Multiset View → ℝ≥0∞) :
    ∀ (A B : List (Idx × ℕ)) (d : Multiset View),
      avgListFixed f (A ++ B) d = avgListFixed (fun e => avgListFixed f B e) A d
  | [], _, _ => rfl
  | (l, n) :: A, B, d => by
      simp only [List.cons_append, avgListFixed]
      congr 1; funext Xs
      exact avgListFixed_append f A B _

/-- `avgN` commutes with `avgN` on independent variables. -/
theorem avgN_comm' {U V : Type} [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    (g : Multiset U → Multiset V → ℝ≥0∞) :
    ∀ (m n : ℕ) (X : Multiset U) (Y : Multiset V),
      avgN (fun Xs => avgN (fun Ys => g Xs Ys) n Y) m X =
        avgN (fun Ys => avgN (fun Xs => g Xs Ys) m X) n Y
  | 0, _, _, _ => rfl
  | m + 1, 0, X, Y => by simp [avgN]
  | m + 1, n + 1, X, Y => by
      simp only [avgN]
      have h1 : (fun u : U => avgN (fun Xs => freshAvg Finset.univ fun v : V => avgN (fun Ys => g Xs Ys) n (Y + {v})) m (X + {u})) =
          fun u => freshAvg Finset.univ fun v => avgN (fun Xs => avgN (fun Ys => g Xs Ys) n (Y + {v})) m (X + {u}) := funext fun u => by
        change avgN (fun Xs => avgN (fun Ys => g Xs Ys) (n + 1) Y) m (X + {u}) = _
        rw [avgN_comm' g m (n + 1) (X + {u}) Y]
        simp only [avgN]
        congr 1; funext v
        exact (avgN_comm' g m n (X + {u}) (Y + {v})).symm
      rw [h1, freshAvg_comm]
      congr 1; funext v
      exact avgN_comm' g (m + 1) n X (Y + {v})

/-- `avgListFixed` commutes with an inner `avgN` on a fresh index `l5`. -/
theorem avgListFixed_comm_avgN (g : Multiset View → ℝ≥0∞) (l5 : Idx) (m : ℕ) :
    ∀ (A : List (Idx × ℕ)) (d : Multiset View),
      avgListFixed (fun e => avgN (fun Xs => g (e + Xs.map (l5, ·))) m 0) A d =
        avgN (fun Xs => avgListFixed g A (d + Xs.map (l5, ·))) m 0
  | [], d => by simp [avgListFixed]
  | (l, n) :: A, d => by
      simp only [avgListFixed]
      have h1 : (fun Ys : Multiset (FTree → FLeaf) =>
            avgListFixed (fun e => avgN (fun Xs => g (e + Xs.map (l5, ·))) m 0) A (d + Ys.map (l, ·))) =
          fun Ys => avgN (fun Xs => avgListFixed g A (d + Ys.map (l, ·) + Xs.map (l5, ·))) m 0 :=
        funext fun Ys => avgListFixed_comm_avgN g l5 m A (d + Ys.map (l, ·))
      rw [h1, avgN_comm']
      congr 1; funext Xs; congr 1; funext Ys
      rw [add_right_comm d (Ys.map (l, ·)) (Xs.map (l5, ·))]

/-- Adding one extra small index only increases `avgListSmK` of a monotone function of `d`. -/
theorem avgListSmK_le_cons (μ : ℝ≥0) {K : ℕ} (hK : 0 < K) {f : Multiset View → ℝ≥0∞}
    (hf : Monotone' f) (l0 : Idx) (ls : List Idx) (d : Multiset View) :
    avgListSmK μ K f ls d ≤ avgListSmK μ K f (l0 :: ls) d := by
  simp only [avgListSmK]
  calc avgListSmK μ K f ls d
      = ∑ n ∈ Finset.range K, pCondK μ K n * avgN (fun _ : Multiset (FTree → FLeaf) => avgListSmK μ K f ls d) n 0 := by
          simp_rw [avgN_const, ← Finset.sum_mul, sum_pCondK μ hK, one_mul]
    _ ≤ ∑ n ∈ Finset.range K, pCondK μ K n * avgN (fun Xs => avgListSmK μ K f ls (d + Xs.map (l0, ·))) n 0 := by
          refine Finset.sum_le_sum fun n _ => mul_le_mul_right (avgN_mono (fun Xs => ?_) n 0) _
          have hmono : ∀ (t : List Idx) (d₁ d₂ : Multiset View), d₁ ≤ d₂ →
              avgListSmK μ K f t d₁ ≤ avgListSmK μ K f t d₂ := by
            intro t
            induction t with
            | nil => intro d₁ d₂ h; exact hf d₁ d₂ h
            | cons b t' ih =>
                intro d₁ d₂ h; simp only [avgListSmK]
                exact Finset.sum_le_sum fun m _ =>
                  mul_le_mul_right (avgN_mono (fun Ys => ih _ _ (add_le_add h le_rfl)) m 0) _
          exact hmono ls d (d + Xs.map (l0, ·)) le_self_add

/-- `avgListSmK` ignores `Xs.map (l5, ·)` on indices `l ≠ l5`, peeling `price` of `l5` out as an additive constant. -/
theorem price_add_single_idx (l5 : Idx) (Xs : Multiset (FTree → FLeaf)) (e : Multiset View)
    (h0 : marksAt l5 e = 0) :
    price (e + Xs.map (l5, ·)) = H0.κE * H0.yM Xs + price e := by
  have hy0 : H0.yM (0 : Multiset (FTree → FLeaf)) = 0 := by
    unfold H0.yM
    have hne : (Finset.univ : Finset FTree).Nonempty := ⟨⟨0, Params.forsTrees_pos⟩, Finset.mem_univ _⟩
    obtain ⟨κ, hκ⟩ := hne
    refine Finset.prod_eq_zero hκ ?_
    simp [H0.φF, H0.CoverF, freshAvg]
  rw [H0.price_decomp, H0.price_decomp]
  unfold H0.κE
  conv_lhs => rw [Fintype.sum_eq_add_sum_compl l5]
  conv_rhs => arg 2; rw [Fintype.sum_eq_add_sum_compl l5]
  rw [marksAt_add_map_eq, ite_eq_left rfl, h0, zero_add, hy0, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne : l5 ≠ l := Ne.symm (by simpa using hl)
  rw [marksAt_add_map_eq, ite_eq_right hne, add_zero]

theorem marksAt_of_avgListSmK_notMem (μ : ℝ≥0) (K : ℕ) (l5 : Idx) :
    ∀ (ls : List Idx), l5 ∉ ls → ∀ (f g : Multiset View → ℝ≥0∞) (d : Multiset View),
      marksAt l5 d = 0 → (∀ e, marksAt l5 e = 0 → f e = g e) →
      avgListSmK μ K f ls d = avgListSmK μ K g ls d
  | [], _, f, g, d, hd, hfg => hfg d hd
  | b :: ls, hnot, f, g, d, hd, hfg => by
      have hne : b ≠ l5 := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : l5 ∉ ls := fun h => hnot (List.mem_cons_of_mem b h)
      simp only [avgListSmK]
      refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
      congr 1; funext Xs
      refine marksAt_of_avgListSmK_notMem μ K l5 ls hnot' f g (d + Xs.map (b, ·)) ?_ hfg
      rw [marksAt_add_map_eq, ite_eq_right hne, add_zero, hd]

theorem marksAt_of_avgListFixed_notMem (l5 : Idx) :
    ∀ (pairs : List (Idx × ℕ)), l5 ∉ pairs.map Prod.fst → ∀ (f g : Multiset View → ℝ≥0∞) (d : Multiset View),
      marksAt l5 d = 0 → (∀ e, marksAt l5 e = 0 → f e = g e) →
      avgListFixed f pairs d = avgListFixed g pairs d
  | [], _, f, g, d, hd, hfg => hfg d hd
  | (b, n) :: pairs, hnot, f, g, d, hd, hfg => by
      have hne : b ≠ l5 := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : l5 ∉ pairs.map Prod.fst := fun h => hnot (List.mem_cons_of_mem b h)
      simp only [avgListFixed]
      congr 1; funext Xs
      refine marksAt_of_avgListFixed_notMem l5 pairs hnot' f g (d + Xs.map (b, ·)) ?_ hfg
      rw [marksAt_add_map_eq, ite_eq_right hne, add_zero, hd]

/-- Peeling off the single `n = 5` bin on a cell `c = (n4?, 1, 0, 0, 0)` into `c0 = (n4?, 0, 0, 0, 0)`
for any monotone function `Φ : ℝ≥0∞ → ℝ≥0∞` of `price d`! -/
theorem cellExpect_peel5_le (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (h5 : c.2.1 = 1) (h6 : c.2.2.1 = 0) (h7 : c.2.2.2.1 = 0) (h8 : c.2.2.2.2 = 0)
    (Φ : ℝ≥0∞ → ℝ≥0∞) (hΦ : Monotone Φ) :
    let c0 : Cell := (c.1, 0, 0, 0, 0)
    cellExpect μ c (fun d => Φ (price d)) ≤
      avgN (fun Xs => cellExpect μ c0 (fun e => Φ (H0.κE * H0.yM Xs + price e))) 5 0 := by
  intro c0
  set n4 := n4Of c with hn4
  have hsum_eq : cellSum c = n4 + 1 := by unfold cellSum; omega
  have hsum0_eq : cellSum c0 = n4 := by rw [hn4]; dsimp only [c0, cellSum, n4Of]; omega
  have hsm_eq : smCut c0 = smCut c := rfl
  have hn4_lt : n4 < allIdx.length := by rw [allIdx_length]; omega
  set l5 : Idx := allIdx[n4]'hn4_lt with hl5
  have hdrop_eq : allIdx.drop n4 = l5 :: allIdx.drop (n4 + 1) := by
    rw [List.drop_eq_getElem_cons hn4_lt]
  have htake1 : (allIdx.drop n4).take 1 = [l5] := by rw [hdrop_eq]; rfl
  have hfp_c : cellFixedPairs c = (allIdx.take n4).map (·, 4) ++ [(l5, 5)] := by
    dsimp only [cellFixedPairs]
    rw [← hn4, h5, h6, h7, h8, htake1]
    simp
  have hfp_c0 : cellFixedPairs c0 = (allIdx.take n4).map (·, 4) := by
    dsimp only [cellFixedPairs, c0]
    rw [show n4Of (c.1, 0, 0, 0, 0) = n4 from hn4.symm]
    simp
  have hsm_c0 : cellSmIdxs c0 = l5 :: cellSmIdxs c := by
    unfold cellSmIdxs
    rw [hsum0_eq, hsum_eq, hdrop_eq]
  have hnd : ((allIdx.take n4) ++ l5 :: allIdx.drop (n4 + 1)).Nodup := by
    rw [← hdrop_eq, List.take_append_drop]; exact allIdx_nodup
  have hl5_not_take : l5 ∉ allIdx.take n4 := fun hm =>
    (List.nodup_append.1 hnd).2.2 l5 hm l5 List.mem_cons_self rfl
  have hl5_not_sm : l5 ∉ cellSmIdxs c := by
    unfold cellSmIdxs; rw [hsum_eq]
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hl5_not_fp : l5 ∉ ((allIdx.take n4).map (·, 4)).map Prod.fst := by
    simpa [List.map_map, Function.comp_def] using hl5_not_take
  unfold cellExpect
  rw [hfp_c, avgListFixed_append]
  simp only [avgListFixed]
  rw [avgListFixed_comm_avgN _ l5 5 ((allIdx.take n4).map (·, 4)) 0]
  refine avgN_mono (fun Xs => ?_) 5 0
  rw [zero_add, hfp_c0, hsm_eq, hsm_c0]
  -- Shift `Xs.map (l5, ·)` out of `avgListFixed`/`avgListSmK`!
  have hshift_sm : ∀ d, avgListSmK μ (smCut c) (fun e => Φ (price e)) (cellSmIdxs c) (d + Xs.map (l5, ·)) =
      avgListSmK μ (smCut c) (fun e => Φ (price (e + Xs.map (l5, ·)))) (cellSmIdxs c) d := by
    have hgen : ∀ (t : List Idx) (d0 : Multiset View),
        avgListSmK μ (smCut c) (fun e => Φ (price e)) t (d0 + Xs.map (l5, ·)) =
        avgListSmK μ (smCut c) (fun e => Φ (price (e + Xs.map (l5, ·)))) t d0 := by
      intro t
      induction t with
      | nil => intro _; rfl
      | cons b t' ih =>
          intro d0; simp only [avgListSmK]
          refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
          congr 1; funext Ys
          rw [add_right_comm d0 (Xs.map (l5, ·)) (Ys.map (b, ·)), ih]
    exact hgen (cellSmIdxs c)
  have hshift_fix : avgListFixed (fun d => avgListSmK μ (smCut c) (fun e => Φ (price e)) (cellSmIdxs c) d)
        ((allIdx.take n4).map (·, 4)) (Xs.map (l5, ·)) =
      avgListFixed (fun d => avgListSmK μ (smCut c) (fun e => Φ (price (e + Xs.map (l5, ·)))) (cellSmIdxs c) d)
        ((allIdx.take n4).map (·, 4)) 0 := by
    have hgen : ∀ (ps : List (Idx × ℕ)) (d0 : Multiset View),
        avgListFixed (fun d => avgListSmK μ (smCut c) (fun e => Φ (price e)) (cellSmIdxs c) d) ps (d0 + Xs.map (l5, ·)) =
        avgListFixed (fun d => avgListSmK μ (smCut c) (fun e => Φ (price (e + Xs.map (l5, ·)))) (cellSmIdxs c) d) ps d0 := by
      intro ps
      induction ps with
      | nil => intro d0; exact hshift_sm d0
      | cons q ps' ih =>
          intro d0; rcases q with ⟨b, m⟩; simp only [avgListFixed]
          congr 1; funext Ys
          rw [add_right_comm d0 (Xs.map (l5, ·)) (Ys.map (b, ·)), ih]
    simpa [zero_add] using hgen ((allIdx.take n4).map (·, 4)) 0
  rw [hshift_fix]
  have hcongr : avgListFixed (fun d => avgListSmK μ (smCut c) (fun e => Φ (price (e + Xs.map (l5, ·)))) (cellSmIdxs c) d)
        ((allIdx.take n4).map (·, 4)) 0 =
      avgListFixed (fun d => avgListSmK μ (smCut c) (fun e => Φ (H0.κE * H0.yM Xs + price e)) (cellSmIdxs c) d)
        ((allIdx.take n4).map (·, 4)) 0 :=
    marksAt_of_avgListFixed_notMem l5 _ hl5_not_fp _ _ 0 (marksAt_zero l5) fun d hd =>
      marksAt_of_avgListSmK_notMem μ (smCut c) l5 _ hl5_not_sm _ _ d hd fun e he => by
        rw [price_add_single_idx l5 Xs e he]
  rw [hcongr]
  refine avgListFixed_mono (fun d => ?_) _ 0
  have hmono_e : Monotone' (fun e => Φ (H0.κE * H0.yM Xs + price e)) := fun e₁ e₂ hle =>
    hΦ (add_le_add le_rfl (price_mono e₁ e₂ hle))
  exact avgListSmK_le_cons μ (smCut_pos c) hmono_e l5 (cellSmIdxs c) d

/-- 4-bucket `ClassLaw` split (`w = 0, 1, 2, ≥ 3`) for a single `n = 5` bin on `c = (n4?, 1, 0, 0, 0)`! -/
theorem cellExpect_split5_le (μ : ℝ≥0) (c : Cell) (hc : cellSum c ≤ 2 ^ subtreeHeight)
    (h5 : c.2.1 = 1) (h6 : c.2.2.1 = 0) (h7 : c.2.2.2.1 = 0) (h8 : c.2.2.2.2 = 0)
    (hk3 : 3 ≤ forsTrees) (Φ : ℝ≥0∞ → ℝ≥0∞) (hΦ : Monotone Φ)
    (hΦ_nt : ∀ y, y ≠ ⊤ → Φ y ≠ ⊤) :
    let c0 : Cell := (c.1, 0, 0, 0, 0)
    let den : ℝ := ((2 ^ forsHeight : ℝ) ^ (5 * forsTrees))
    let w0 : ℕ := H0.lawWt forsTrees forsHeight 5 0 0
    let w1 : ℕ := H0.lawWt forsTrees forsHeight 5 1 0 + H0.lawWt forsTrees forsHeight 5 1 1
    let w2 : ℕ := H0.lawWt forsTrees forsHeight 5 2 0 + H0.lawWt forsTrees forsHeight 5 2 1 +
      H0.lawWt forsTrees forsHeight 5 2 2
    let w3 : ℕ := (2 ^ forsHeight) ^ (5 * forsTrees) - H0.lawMass forsTrees forsHeight 5 3
    let yOf : ℕ → ℝ≥0∞ := fun w =>
      ENNReal.ofReal (H0.κE.toReal * (H0.lawY forsTrees 5 w 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)
    cellExpect μ c (fun d => Φ (price d)) ≤
      ENNReal.ofReal ((w0 : ℝ) / den) * cellExpect μ c0 (fun e => Φ (yOf 0 + price e)) +
      ENNReal.ofReal ((w1 : ℝ) / den) * cellExpect μ c0 (fun e => Φ (yOf 1 + price e)) +
      ENNReal.ofReal ((w2 : ℝ) / den) * cellExpect μ c0 (fun e => Φ (yOf 2 + price e)) +
      ENNReal.ofReal ((w3 : ℝ) / den) * cellExpect μ c0 (fun e => Φ (yOf 3 + price e)) := by
  intro c0 den w0 w1 w2 w3 yOf
  have hpeel := cellExpect_peel5_le μ c hc h5 h6 h7 h8 Φ hΦ
  -- Define real-valued monotone `F z := (cellExpect μ c0 (fun e => Φ (ENNReal.ofReal z + price e))).toReal`
  set F : ℝ → ℝ := fun z => (cellExpect μ c0 (fun e => Φ (ENNReal.ofReal z + price e))).toReal with hF_def
  have hce_nt : ∀ z : ℝ, cellExpect μ c0 (fun e => Φ (ENNReal.ofReal z + price e)) ≠ ⊤ := fun z => by
    have hle_const : ∀ e, Φ (ENNReal.ofReal z + price e) ≤ Φ (ENNReal.ofReal z + 1) := fun e =>
      hΦ (add_le_add le_rfl ((price_le_landing e).trans ForsPrice.landing_le_one))
    exact ne_top_of_le_ne_top (hΦ_nt _ (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩))
      ((cellExpect_mono μ c0 hle_const).trans (le_of_eq (cellExpect_const μ c0 _)))
  have hF0 : ∀ z, 0 ≤ F z := fun _ => ENNReal.toReal_nonneg
  have hFm : Monotone F := fun a b hab =>
    ENNReal.toReal_mono (hce_nt b) (cellExpect_mono μ c0 fun e => hΦ (add_le_add (ENNReal.ofReal_le_ofReal hab) le_rfl))
  have hrew : (fun Xs => cellExpect μ c0 (fun e => Φ (H0.κE * H0.yM Xs + price e))) =
      fun Xs => ENNReal.ofReal (F (H0.κE.toReal * (H0.yM Xs).toReal)) := funext fun Xs => by
    have hκ_nt : H0.κE ≠ ⊤ := by unfold H0.κE; exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ForsPrice.landing_le_one) (ENNReal.inv_ne_top.2 (by positivity))
    have hy_nt : H0.yM Xs ≠ ⊤ := H0.yM_ne_top Xs
    have hmul : H0.κE * H0.yM Xs = ENNReal.ofReal (H0.κE.toReal * (H0.yM Xs).toReal) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hκ_nt, ENNReal.ofReal_toReal hy_nt]
    rw [hmul, hF_def, ENNReal.ofReal_toReal (hce_nt _)]
  have hcl := H0.avgN_classLaw forsTrees forsHeight 5 3 rfl rfl (by norm_num) hk3 F hF0 hFm
  refine hpeel.trans ?_
  rw [hrew]
  refine hcl.trans ?_
  -- Expand `lawStates 3 = [(0,0), (1,0), (1,1), (2,0), (2,1), (2,2)]` and use `lawY k 5 w v ≤ lawY k 5 w 0`
  have hls3 : H0.lawStates 3 = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)] := rfl
  have hY11 : H0.lawY forsTrees 5 1 1 ≤ H0.lawY forsTrees 5 1 0 := by
    unfold H0.lawY; simp only [Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, mul_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hY21 : H0.lawY forsTrees 5 2 1 ≤ H0.lawY forsTrees 5 2 0 := by
    unfold H0.lawY; simp only [Nat.sub_zero, pow_zero, mul_one, pow_one]
    calc 5 ^ (forsTrees - 2) * (5 - 1) ^ (2 - 1) * (5 - 2) ^ 1
        ≤ 5 ^ (forsTrees - 2) * (5 - 1) ^ (2 - 1) * (5 - 1) ^ 1 := by gcongr; omega
      _ = 5 ^ (forsTrees - 2) * (5 - 1) ^ 2 := by rw [mul_assoc, ← pow_add]
  have hY22 : H0.lawY forsTrees 5 2 2 ≤ H0.lawY forsTrees 5 2 0 := by
    unfold H0.lawY; simp only [Nat.sub_self, Nat.sub_zero, pow_zero, mul_one]
    gcongr; omega
  have hF_le : ∀ w v, H0.lawY forsTrees 5 w v ≤ H0.lawY forsTrees 5 w 0 →
      F (H0.κE.toReal * (H0.lawY forsTrees 5 w v : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) ≤
      F (H0.κE.toReal * (H0.lawY forsTrees 5 w 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) := fun w v hle =>
    hFm (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) ENNReal.toReal_nonneg) (by positivity))
  have hden_pos : (0 : ℝ) < den := by positivity
  set f0 := F (H0.κE.toReal * (H0.lawY forsTrees 5 0 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)
  set f1 := F (H0.κE.toReal * (H0.lawY forsTrees 5 1 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)
  set f2 := F (H0.κE.toReal * (H0.lawY forsTrees 5 2 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)
  set f3 := F (H0.κE.toReal * (H0.lawY forsTrees 5 3 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)
  have hce_eq : ∀ w : ℕ, cellExpect μ c0 (fun e => Φ (yOf w + price e)) =
      ENNReal.ofReal (F (H0.κE.toReal * (H0.lawY forsTrees 5 w 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)) := fun w => by
    rw [hF_def, ENNReal.ofReal_toReal (hce_nt _)]
  rw [hce_eq 0, hce_eq 1, hce_eq 2, hce_eq 3]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hF0 _)) (mul_nonneg (by positivity) (hF0 _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by positivity) (hF0 _)) (mul_nonneg (by positivity) (hF0 _))) (mul_nonneg (by positivity) (hF0 _)),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg (by positivity) (hF0 _)) (mul_nonneg (by positivity) (hF0 _))) (mul_nonneg (by positivity) (hF0 _))) (mul_nonneg (by positivity) (hF0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hls3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h11 := hF_le 1 1 hY11
  have h21 := hF_le 2 1 hY21
  have h22 := hF_le 2 2 hY22
  have hnum_le :
      (H0.lawWt forsTrees forsHeight 5 0 0 : ℝ) * f0 +
      ((H0.lawWt forsTrees forsHeight 5 1 0 : ℝ) * f1 +
       ((H0.lawWt forsTrees forsHeight 5 1 1 : ℝ) * F (H0.κE.toReal * (H0.lawY forsTrees 5 1 1 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) +
        ((H0.lawWt forsTrees forsHeight 5 2 0 : ℝ) * f2 +
         ((H0.lawWt forsTrees forsHeight 5 2 1 : ℝ) * F (H0.κE.toReal * (H0.lawY forsTrees 5 2 1 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) +
          (H0.lawWt forsTrees forsHeight 5 2 2 : ℝ) * F (H0.κE.toReal * (H0.lawY forsTrees 5 2 2 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees))))) +
      (w3 : ℝ) * f3 ≤
      (w0 : ℝ) * f0 + (w1 : ℝ) * f1 + (w2 : ℝ) * f2 + (w3 : ℝ) * f3 := by
    have hw1c : (w1 : ℝ) = (H0.lawWt forsTrees forsHeight 5 1 0 : ℝ) + (H0.lawWt forsTrees forsHeight 5 1 1 : ℝ) := by
      simp [w1]
    have hw2c : (w2 : ℝ) = (H0.lawWt forsTrees forsHeight 5 2 0 : ℝ) + (H0.lawWt forsTrees forsHeight 5 2 1 : ℝ) +
        (H0.lawWt forsTrees forsHeight 5 2 2 : ℝ) := by
      simp [w2]
    rw [hw1c, hw2c]
    have hnn11 : (0 : ℝ) ≤ H0.lawWt forsTrees forsHeight 5 1 1 := Nat.cast_nonneg _
    have hnn21 : (0 : ℝ) ≤ H0.lawWt forsTrees forsHeight 5 2 1 := Nat.cast_nonneg _
    have hnn22 : (0 : ℝ) ≤ H0.lawWt forsTrees forsHeight 5 2 2 := Nat.cast_nonneg _
    nlinarith
  calc _ ≤ ((w0 : ℝ) * f0 + (w1 : ℝ) * f1 + (w2 : ℝ) * f2 + (w3 : ℝ) * f3) / den :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = (w0 : ℝ) / den * f0 + (w1 : ℝ) / den * f1 + (w2 : ℝ) / den * f2 + (w3 : ℝ) / den * f3 := by ring

/-! ### Exact Multinomial `n ≥ 6` + `priceCap5` decomposition for `excFn` -/

/-- Upper cap on `yM Ms` for `Ms.card ≤ 5`: `(5 / 2^a)^k`. -/
noncomputable def yM5Max : ℝ≥0∞ :=
  ((5 : ℝ≥0∞) / ((2 ^ forsHeight : ℕ) : ℝ≥0∞)) ^ forsTrees

theorem yM5Max_ne_top : yM5Max ≠ ⊤ := by
  unfold yM5Max
  exact ENNReal.pow_ne_top (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity))

theorem yM_le_yM5Max_of_card_le5 (Ms : Multiset (FTree → FLeaf)) (hc : Ms.card ≤ 5) :
    H0.yM Ms ≤ yM5Max := by
  have h1 := H0.yM_toReal_le_card Ms
  have h5 : ((Ms.card : ℝ) / H0.leavesR) ^ forsTrees ≤ ((5 : ℝ) / (2 ^ forsHeight : ℝ)) ^ forsTrees := by
    unfold H0.leavesR
    refine pow_le_pow_left₀ (by positivity) ?_ _
    gcongr; exact_mod_cast hc
  rw [← ENNReal.ofReal_toReal (H0.yM_ne_top Ms)]
  refine (ENNReal.ofReal_le_ofReal (h1.trans h5)).trans (le_of_eq ?_)
  unfold yM5Max
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  push_cast; rfl

theorem yM_mono {Ms₁ Ms₂ : Multiset (FTree → FLeaf)} (hle : Ms₁ ≤ Ms₂) : H0.yM Ms₁ ≤ H0.yM Ms₂ := by
  unfold H0.yM
  refine Finset.prod_le_prod fun κ _ => ?_
  unfold H0.φF
  refine freshAvg_mono _ fun t _ => ?_
  by_cases h : H0.CoverF t (Ms₁.map fun m => m κ)
  · have h2 : H0.CoverF t (Ms₂.map fun m => m κ) := Multiset.mem_of_le (Multiset.map_le_map hle) h
    simp [h, h2]
  · simp [h]

/-- 5-capped per-index cover value: monotone in `Ms`, equals `yM Ms` for `Ms.card ≤ 5`, and `≤ yM5Max`. -/
noncomputable def yMCap5 (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  min (H0.yM Ms) yM5Max

theorem yMCap5_eq_of_card_le5 (Ms : Multiset (FTree → FLeaf)) (hc : Ms.card ≤ 5) :
    yMCap5 Ms = H0.yM Ms :=
  min_eq_left (yM_le_yM5Max_of_card_le5 Ms hc)

theorem yMCap5_le_yM5Max (Ms : Multiset (FTree → FLeaf)) : yMCap5 Ms ≤ yM5Max :=
  min_le_right _ _

theorem yMCap5_le_yM (Ms : Multiset (FTree → FLeaf)) : yMCap5 Ms ≤ H0.yM Ms :=
  min_le_left _ _

theorem yMCap5_mono {Ms₁ Ms₂ : Multiset (FTree → FLeaf)} (hle : Ms₁ ≤ Ms₂) :
    yMCap5 Ms₁ ≤ yMCap5 Ms₂ :=
  min_le_min (yM_mono hle) le_rfl

/-- 5-capped total price: monotone in `d`, `IndexSymm`, equals `price d` when every index has `≤ 5` views. -/
noncomputable def priceCap5 (d : Multiset View) : ℝ≥0∞ :=
  ∑ l : Idx, H0.κE * yMCap5 (marksAt l d)

theorem priceCap5_le_price (d : Multiset View) : priceCap5 d ≤ price d := by
  rw [H0.price_decomp]; unfold priceCap5
  exact Finset.sum_le_sum fun l _ => mul_le_mul_right (yMCap5_le_yM _) _

theorem priceCap5_mono : Monotone' priceCap5 := fun d₁ d₂ hle => by
  unfold priceCap5
  refine Finset.sum_le_sum fun l _ => mul_le_mul_right (yMCap5_mono ?_) _
  unfold marksAt; exact Multiset.map_le_map (Multiset.filter_le_filter _ hle)

theorem priceCap5_indexSymm : IndexSymm priceCap5 := fun σ d => by
  unfold priceCap5
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun l _ => by rw [marksAt_map_perm, Equiv.symm_apply_apply]

theorem priceCap5_eq_price_of_le5 (d : Multiset View) (h : ∀ l : Idx, (marksAt l d).card ≤ 5) :
    priceCap5 d = price d := by
  rw [H0.price_decomp]; unfold priceCap5 H0.κE
  refine Finset.sum_congr rfl fun l _ => by rw [yMCap5_eq_of_card_le5 _ (h l)]

/-- 5-capped excess cover probability: monotone, bounded by 1, `IndexSymm`. -/
noncomputable def excFnCap5 (x : ℕ) (d : Multiset View) : ℝ≥0∞ :=
  (1 - (1 - priceCap5 d) ^ x) - (1 - budget 0 x)

theorem excFnCap5_mono (x : ℕ) : Monotone' (excFnCap5 x) := fun d₁ d₂ hle =>
  tsub_le_tsub_right (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left (priceCap5_mono d₁ d₂ hle) 1) x) 1) _

theorem excFnCap5_le_one (x : ℕ) (d : Multiset View) : excFnCap5 x d ≤ 1 :=
  tsub_le_self.trans tsub_le_self

theorem excFnCap5_indexSymm (x : ℕ) : IndexSymm (excFnCap5 x) := fun σ d => by
  unfold excFnCap5; rw [priceCap5_indexSymm σ d]

/-- Exact hinge-concave upper bound on `excFnCap5 x d` (identical proof to `excFn_le_budget_hinge`). -/
theorem excFnCap5_le_budget_hinge {x : ℕ} (hx : (x : ℝ) < spaceReal)
    {b_star : ℝ≥0∞} (hb1 : b_star < 1) (hB_le : budget 0 x ≤ (1 - b_star) ^ x) (d : Multiset View) :
    excFnCap5 x d ≤ budget 0 x * (1 - (1 - (priceCap5 d - b_star) / (1 - b_star)) ^ x) := by
  have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hx)
  have h1b_pos : (1 : ℝ≥0∞) - b_star ≠ 0 := (tsub_pos_iff_lt.2 hb1).ne'
  have h1b_nt : (1 : ℝ≥0∞) - b_star ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hP_nt : priceCap5 d ≠ ⊤ := ne_top_of_le_ne_top (price_ne_top d) (priceCap5_le_price d)
  unfold excFnCap5
  by_cases hPb : priceCap5 d ≤ b_star
  · have hle : budget 0 x ≤ (1 - priceCap5 d) ^ x := hB_le.trans (pow_le_pow_left' (tsub_le_tsub_left hPb 1) x)
    rw [tsub_eq_zero_of_le (tsub_le_tsub_left hle 1)]; exact bot_le
  · have hbP : b_star ≤ priceCap5 d := le_of_not_ge hPb
    have hsub_eq : (1 - (1 - priceCap5 d) ^ x) - (1 - budget 0 x) = budget 0 x - (1 - priceCap5 d) ^ x := by
      have h1 : (1 - priceCap5 d) ^ x ≤ 1 := pow_le_one' tsub_le_self x
      by_cases hle : budget 0 x ≤ (1 - priceCap5 d) ^ x
      · rw [tsub_eq_zero_of_le (tsub_le_tsub_left hle 1), tsub_eq_zero_of_le hle]
      · have hlt : (1 - priceCap5 d) ^ x ≤ budget 0 x := le_of_not_ge hle
        symm
        refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self : 1 - budget 0 x ≤ 1)) ?_
        have hnt2 : (1 - priceCap5 d) ^ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
        rw [← ENNReal.add_right_inj hnt2]
        calc (1 - priceCap5 d) ^ x + (budget 0 x - (1 - priceCap5 d) ^ x + (1 - budget 0 x))
            = ((1 - priceCap5 d) ^ x + (budget 0 x - (1 - priceCap5 d) ^ x)) + (1 - budget 0 x) := by ring
          _ = budget 0 x + (1 - budget 0 x) := by rw [add_tsub_cancel_of_le hlt]
          _ = 1 := add_tsub_cancel_of_le hB1
          _ = (1 - priceCap5 d) ^ x + (1 - (1 - priceCap5 d) ^ x) := (add_tsub_cancel_of_le h1).symm
    rw [hsub_eq]
    by_cases hP1 : 1 ≤ priceCap5 d
    · have hge1 : 1 ≤ (priceCap5 d - b_star) / (1 - b_star) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl h1b_pos) (Or.inl h1b_nt), one_mul]
        exact tsub_le_tsub_right hP1 b_star
      rw [tsub_eq_zero_of_le hge1]
      cases x with
      | zero => rw [pow_zero, tsub_eq_zero_of_le hB1]; exact bot_le
      | succ n => rw [zero_pow (Nat.succ_ne_zero n), tsub_zero, mul_one]; exact tsub_le_self
    · have hPlt : priceCap5 d < 1 := lt_of_not_ge hP1
      have hs_le : (priceCap5 d - b_star) / (1 - b_star) ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl h1b_pos) (Or.inl h1b_nt), one_mul]
        exact tsub_le_tsub_right hPlt.le b_star
      have hfac : (1 - b_star) * (1 - (priceCap5 d - b_star) / (1 - b_star)) = 1 - priceCap5 d := by
        rw [ENNReal.mul_sub (fun _ _ => h1b_nt), mul_one, ENNReal.mul_div_cancel h1b_pos h1b_nt]
        have h1 : (1 - priceCap5 d) + (priceCap5 d - b_star) = 1 - b_star := by
          refine ENNReal.eq_sub_of_add_eq (ne_top_of_lt (hb1.trans ENNReal.one_lt_top)) ?_
          calc (1 - priceCap5 d) + (priceCap5 d - b_star) + b_star
              = (1 - priceCap5 d) + ((priceCap5 d - b_star) + b_star) := by ring
            _ = (1 - priceCap5 d) + priceCap5 d := by rw [tsub_add_cancel_of_le hbP]
            _ = 1 := tsub_add_cancel_of_le hPlt.le
        exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hP_nt tsub_le_self) h1).symm
      rw [← hfac, mul_pow]
      set r := (1 - (priceCap5 d - b_star) / (1 - b_star)) ^ x
      have hr1 : r ≤ 1 := pow_le_one' tsub_le_self x
      have hB_nt : budget 0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
      calc budget 0 x - (1 - b_star) ^ x * r
          ≤ budget 0 x - budget 0 x * r := tsub_le_tsub_left (mul_le_mul_left hB_le r) _
        _ = budget 0 x * (1 - r) := by rw [ENNReal.mul_sub (fun _ _ => hB_nt), mul_one]

/-- Pointwise decomposition of `excFn x d` into 5-capped part + union bound over bins with count ≥ 6. -/
theorem excFn_le_cap5_add_ge6 (x : ℕ) (d : Multiset View) :
    excFn x d ≤ excFnCap5 x d + ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0 := by
  by_cases hex : ∃ l : Idx, 6 ≤ (marksAt l d).card
  · obtain ⟨l, hl⟩ := hex
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ l))
    rw [ite_eq_left hl]
  · push Not at hex
    have hle5 : ∀ l : Idx, (marksAt l d).card ≤ 5 := fun l => Nat.lt_succ_iff.1 (hex l)
    have heq : excFn x d = excFnCap5 x d := by unfold excFn excFnCap5; rw [priceCap5_eq_price_of_le5 d hle5]
    rw [heq]; exact le_self_add

/-- Linearity of `fresh` over finite sums and scalar multiples. -/
theorem fresh_add_fn {α : Type} [DecidableEq α] (U : Finset α) (F G : Multiset α → ℝ≥0∞) :
    ∀ n d, fresh U (fun e => F e + G e) n d = fresh U F n d + fresh U G n d
  | 0, _ => rfl
  | n + 1, d => by simp only [fresh, fresh_add_fn U F G n, freshAvg_add]

theorem fresh_finset_sum {α β : Type} [DecidableEq α] (U : Finset α) (hU : U.Nonempty)
    (s : Finset β) (F : β → Multiset α → ℝ≥0∞) (n : ℕ) (d : Multiset α) :
    fresh U (fun e => ∑ b ∈ s, F b e) n d = ∑ b ∈ s, fresh U (F b) n d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      clear F
      induction n generalizing d with
      | zero => rfl
      | succ n ih => simp only [fresh, ih, freshAvg_const U hU]
  | insert a s ha ih =>
      have h1 : (fun e => ∑ b ∈ insert a s, F b e) = fun e => F a e + ∑ b ∈ s, F b e :=
        funext fun e => Finset.sum_insert ha
      rw [h1, fresh_add_fn, ih, Finset.sum_insert ha]

theorem fresh_mono_fn {α : Type} [DecidableEq α] (U : Finset α) {F G : Multiset α → ℝ≥0∞}
    (h : ∀ e, F e ≤ G e) : ∀ n d, fresh U F n d ≤ fresh U G n d
  | 0, d => h d
  | n + 1, d => freshAvg_mono U fun u _ => fresh_mono_fn U h n (d + {u})

theorem fresh_const_mul {α : Type} [DecidableEq α] (U : Finset α) (c : ℝ≥0∞) (F : Multiset α → ℝ≥0∞) :
    ∀ n d, fresh U (fun e => c * F e) n d = c * fresh U F n d
  | 0, _ => rfl
  | n + 1, d => by simp only [fresh, fresh_const_mul U c F n, freshAvg_mul]

/-- `avgMs` is linear in sums and monotone in functions. -/
theorem avgMs_add_fn (f g : Multiset View → ℝ≥0∞) (e : Multiset Idx) :
    avgMs (fun d => f d + g d) e = avgMs f e + avgMs g e := by
  induction e using Quot.inductionOn with
  | _ L =>
    change avgL (fun d => f d + g d) L 0 = avgL f L 0 + avgL g L 0
    have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun e => f e + g e) A d = avgL f A d + avgL g A d := by
      intro A; induction A with
      | nil => intro _; rfl
      | cons a A ih => intro d; simp only [avgL, ih, freshAvg_add]
    exact hgen L 0

theorem avgMs_finset_sum {β : Type} (s : Finset β) (f : β → Multiset View → ℝ≥0∞) (e : Multiset Idx) :
    avgMs (fun d => ∑ b ∈ s, f b d) e = ∑ b ∈ s, avgMs (f b) e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      induction e using Quot.inductionOn with
      | _ L =>
        change avgL (fun _ => 0) L 0 = 0
        have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => (0 : ℝ≥0∞)) A d = 0 := by
          intro A; induction A with
          | nil => intro _; rfl
          | cons a A ih => intro d; simp only [avgL, ih, freshAvg_const']
        exact hgen L 0
  | insert a s ha ih =>
      have h1 : (fun d => ∑ b ∈ insert a s, f b d) = fun d => f a d + ∑ b ∈ s, f b d :=
        funext fun d => Finset.sum_insert ha
      rw [h1, avgMs_add_fn, ih, Finset.sum_insert ha]

theorem avgMs_mono_fn {f g : Multiset View → ℝ≥0∞} (h : ∀ d, f d ≤ g d) (e : Multiset Idx) :
    avgMs f e ≤ avgMs g e := by
  induction e using Quot.inductionOn with
  | _ L =>
    change avgL f L 0 ≤ avgL g L 0
    have hgen : ∀ (A : List Idx) (d : Multiset View), avgL f A d ≤ avgL g A d := by
      intro A; induction A with
      | nil => intro d; exact h d
      | cons a A ih => intro d; simp only [avgL]; exact freshAvg_mono _ fun _ _ => ih _
    exact hgen L 0

/-- Jensen's inequality for `1 - (1 - h e)^x` under `fresh U · n d`! -/
theorem fresh_jensen_one_sub_pow {α : Type} [DecidableEq α] (U : Finset α) (hU : U.Nonempty)
    (x : ℕ) {h : Multiset α → ℝ≥0∞} (hh : ∀ e, h e ≤ 1) :
    ∀ n d, fresh U (fun e => 1 - (1 - h e) ^ x) n d ≤ 1 - (1 - fresh U h n d) ^ x
  | 0, d => le_rfl
  | n + 1, d => by
      simp only [fresh]
      have hstep : freshAvg U (fun u => fresh U (fun e => 1 - (1 - h e) ^ x) n (d + {u})) ≤
          freshAvg U (fun u => 1 - (1 - fresh U h n (d + {u})) ^ x) :=
        freshAvg_mono U fun u _ => fresh_jensen_one_sub_pow U hU x hh n (d + {u})
      refine hstep.trans ?_
      unfold freshAvg
      have hw1 : ∑ _u ∈ U, ((U.card : ℝ≥0∞)⁻¹) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel (by exact_mod_cast hU.card_pos.ne')
          (ENNReal.natCast_ne_top _)]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact one_sub_pow_jensen U (fun _ => (U.card : ℝ≥0∞)⁻¹) (fun u => fresh U h n (d + {u})) hw1
        (fun u _ => fresh_le_const U hU hh n (d + {u})) x

/-- Jensen's inequality for `1 - (1 - h d)^x` under `avgMs`! -/
theorem avgMs_jensen_one_sub_pow (x : ℕ) {h : Multiset View → ℝ≥0∞} (hh : ∀ d, h d ≤ 1)
    (e : Multiset Idx) :
    avgMs (fun d => 1 - (1 - h d) ^ x) e ≤ 1 - (1 - avgMs h e) ^ x := by
  induction e using Quot.inductionOn with
  | _ L =>
    change avgL (fun d => 1 - (1 - h d) ^ x) L 0 ≤ 1 - (1 - avgL h L 0) ^ x
    have hgen : ∀ (A : List Idx) (d : Multiset View),
        avgL (fun d' => 1 - (1 - h d') ^ x) A d ≤ 1 - (1 - avgL h A d) ^ x := by
      intro A; induction A with
      | nil => intro _; exact le_rfl
      | cons a A ih =>
          intro d; simp only [avgL]
          refine (freshAvg_mono _ fun m _ => ih (d + {(a, m)})).trans ?_
          unfold freshAvg
          have hw1 : ∑ _m ∈ (Finset.univ : Finset (FTree → FLeaf)),
              ((Finset.univ : Finset (FTree → FLeaf)).card : ℝ≥0∞)⁻¹ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel (by exact_mod_cast Finset.univ_nonempty.card_pos.ne')
              (ENNReal.natCast_ne_top _)]
          have hle1 : ∀ (B : List Idx) (d0 : Multiset View), avgL h B d0 ≤ 1 := by
            intro B; induction B with
            | nil => intro d0; exact hh d0
            | cons b B ihB => intro d0; simp only [avgL]; exact (freshAvg_mono _ fun _ _ => ihB _).trans (le_of_eq (freshAvg_const' 1))
          rw [Finset.mul_sum, Finset.mul_sum]
          exact one_sub_pow_jensen Finset.univ (fun _ => ((Finset.univ : Finset (FTree → FLeaf)).card : ℝ≥0∞)⁻¹)
            (fun m => avgL h A (d + {(a, m)})) hw1 (fun m _ => hle1 A (d + {(a, m)})) x
    exact hgen L 0

/-- Exact `avgMs` of an `l0`-count indicator + `f` when `l0 ∉ e`: `count l0 = k` deterministically! -/
theorem avgMs_replicate_add (f : Multiset View → ℝ≥0∞) (l0 : Idx) (k : ℕ) (e : Multiset Idx) :
    avgMs f (Multiset.replicate k l0 + e) =
      avgN (fun Xs => avgMs (fun d => f (d + Xs.map (l0, ·))) e) k 0 := by
  induction e using Quot.inductionOn with
  | _ L =>
    change avgMs f (Multiset.replicate k l0 + (L : Multiset Idx)) =
      avgN (fun Xs => avgMs (fun d => f (d + Xs.map (l0, ·))) (L : Multiset Idx)) k 0
    have hcoe : Multiset.replicate k l0 + (L : Multiset Idx) = ((List.replicate k l0 ++ L : List Idx) : Multiset Idx) := by
      rw [← Multiset.coe_replicate, Multiset.coe_add]
    rw [hcoe, avgMs_coe]; simp_rw [avgMs_coe]
    have hgen : ∀ (A B : List Idx) (d : Multiset View),
        avgL f (A ++ B) d = avgL (fun e => avgL f B e) A d := by
      intro A B; induction A with
      | nil => intro _; rfl
      | cons a A ih => intro d; simp only [List.cons_append, avgL]; congr 1; funext m; exact ih _
    rw [hgen (List.replicate k l0) L 0, ← avgN_eq_avgL_replicate]
    congr 1; funext Xs; rw [zero_add]
    have hshift : ∀ (B : List Idx) (d0 : Multiset View),
        avgL f B (d0 + Xs.map (l0, ·)) = avgL (fun d => f (d + Xs.map (l0, ·))) B d0 := by
      intro B; induction B with
      | nil => intro _; rfl
      | cons b B ih =>
          intro d0; simp only [avgL]; congr 1; funext m
          rw [add_right_comm d0 (Xs.map (l0, ·)) {(b, m)}, ih]
    simpa [zero_add] using hshift L 0

/-- `avgMs` preserves the exact count of `l0` in `marksAt l0 d`! -/
theorem avgMs_congr_card (l0 : Idx) (e : Multiset Idx) (f g : Multiset View → ℝ≥0∞)
    (h : ∀ d, (marksAt l0 d).card = e.count l0 → f d = g d) :
    avgMs f e = avgMs g e := by
  induction e using Quot.inductionOn with
  | _ L =>
    change avgL f L 0 = avgL g L 0
    have hgen : ∀ (A : List Idx) (d : Multiset View),
        (∀ d', (marksAt l0 d').card = (marksAt l0 d).card + A.count l0 → f d' = g d') →
        avgL f A d = avgL g A d := by
      intro A; induction A with
      | nil => intro d hd; exact hd d (by simp)
      | cons a A ih =>
          intro d hd; simp only [avgL]; congr 1; funext m
          refine ih (d + {(a, m)}) fun d' hd' => hd d' ?_
          rw [hd']
          have hma : (marksAt l0 (d + {(a, m)})).card = (marksAt l0 d).card + if a = l0 then 1 else 0 := by
            unfold marksAt
            rw [Multiset.filter_add, Multiset.map_add, Multiset.card_add, Multiset.card_map]
            by_cases ha : a = l0
            · subst ha; simp [Multiset.filter_singleton]
            · simp [ha, Multiset.filter_singleton]
          rw [hma, List.count_cons]
          by_cases ha : a = l0
          · subst ha; simp; omega
          · simp [ha, beq_eq_false_iff_ne.2 (Ne.symm ha)]
    refine hgen L 0 fun d' hd' => h d' ?_
    rw [hd', marksAt_zero, Multiset.card_zero, zero_add]
    exact (Multiset.coe_count l0 L).symm

/-- Exact symmetry: `fresh Finset.univ (avgMs (f l)) S 0` is independent of `l` when `f` is equivariant! -/
theorem fresh_univ_avgMs_equiv {f : Idx → Multiset View → ℝ≥0∞}
    (heq : ∀ (σ : Equiv.Perm Idx) (l : Idx) (d : Multiset View),
      f (σ l) (d.map fun v => (σ v.1, v.2)) = f l d)
    (l₁ l₂ : Idx) (S : ℕ) :
    fresh Finset.univ (avgMs (f l₁)) S 0 = fresh Finset.univ (avgMs (f l₂)) S 0 := by
  set σ : Equiv.Perm Idx := Equiv.swap l₁ l₂ with hσ
  have h1 : ∀ e : Multiset Idx, avgMs (f l₁) e = avgMs (f l₂) (e.map σ) := fun e => by
    have hsw : σ l₁ = l₂ := Equiv.swap_apply_left l₁ l₂
    induction e using Quot.inductionOn with
    | _ L =>
      change avgL (f l₁) L 0 = avgL (f l₂) (L.map σ) 0
      have hgen : ∀ (A : List Idx) (d : Multiset View),
          avgL (f l₁) A d = avgL (f l₂) (A.map σ) (d.map fun v => (σ v.1, v.2)) := by
        intro A; induction A with
        | nil => intro d; rw [← hsw]; exact (heq σ l₁ d).symm
        | cons a A ih =>
            intro d; simp only [List.map_cons, avgL]; congr 1; funext m
            rw [ih, Multiset.map_add, Multiset.map_singleton]
      simpa using hgen L 0
  have hgen_f : ∀ n d, fresh Finset.univ (avgMs (f l₁)) n d =
      fresh Finset.univ (avgMs (f l₂)) n (d.map σ) := by
    intro n; induction n with
    | zero => intro d; exact h1 d
    | succ n ih =>
        intro d; simp only [fresh]
        unfold freshAvg; congr 1
        refine Finset.sum_bij (fun u _ => σ u) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => σ.injective h)
          (fun b _ => ⟨σ.symm b, Finset.mem_univ _, σ.apply_symm_apply b⟩)
          (fun u _ => by rw [ih, Multiset.map_add, Multiset.map_singleton])
  simpa using hgen_f S 0

/-- Exact Multinomial expectation of `price` over any nonempty subset `U : Finset Idx`! -/
theorem fresh_price_eq_bin (U : Finset Idx) (hU : U.Nonempty) (R : ℕ) :
    fresh U (avgMs (fun d => ∑ l ∈ U, H0.κE * H0.yM (marksAt l d))) R 0 =
      (U.card : ℝ≥0∞) *
        ∑ j ∈ Finset.range (R + 1),
          binW (ENNReal.ofReal (1 / (U.card : ℝ))) R j * avgN (fun Xs => H0.κE * H0.yM Xs) j 0 := by
  have hsum : (fun e : Multiset Idx => avgMs (fun d => ∑ l ∈ U, H0.κE * H0.yM (marksAt l d)) e) =
      fun e => ∑ l ∈ U, avgMs (fun d => H0.κE * H0.yM (marksAt l d)) e :=
    funext fun e => avgMs_finset_sum U (fun l d => H0.κE * H0.yM (marksAt l d)) e
  change fresh U (fun e => avgMs (fun d => ∑ l ∈ U, H0.κE * H0.yM (marksAt l d)) e) R 0 = _
  rw [hsum, fresh_finset_sum U hU]
  have hone : ∀ l ∈ U, fresh U (avgMs (fun d => H0.κE * H0.yM (marksAt l d))) R 0 =
      ∑ j ∈ Finset.range (R + 1),
        binW (ENNReal.ofReal (1 / (U.card : ℝ))) R j * avgN (fun Xs => H0.κE * H0.yM Xs) j 0 := fun l hl => by
    by_cases hU1 : (U.erase l).Nonempty
    · have hins : insert l (U.erase l) = U := Finset.insert_erase hl
      have hcard : ((U.erase l).card : ℝ) + 1 = (U.card : ℝ) := by
        have := Finset.card_erase_add_one hl; exact_mod_cast this
      conv_lhs => rw [← hins]
      rw [fresh_insert_eq_bin l (U.erase l) (Finset.notMem_erase l U) hU1 _ R 0, hcard]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      rw [zero_add]
      have hconst : ∀ (n : ℕ) (e : Multiset Idx), l ∉ e →
          fresh (U.erase l) (fun e' => avgMs (fun d => H0.κE * H0.yM (marksAt l d)) (Multiset.replicate j l + e')) n e =
            avgN (fun Xs => H0.κE * H0.yM Xs) j 0 := by
        intro n; induction n with
        | zero =>
            intro e hne
            simp only [fresh]
            rw [avgMs_replicate_add]
            congr 1; funext Xs
            have h0 : ∀ (B : List Idx) (d : Multiset View), l ∉ B → marksAt l d = 0 →
                avgL (fun d' => H0.κE * H0.yM (marksAt l (d' + Xs.map (l, ·)))) B d = H0.κE * H0.yM Xs := by
              intro B; induction B with
              | nil => intro d _ hd; simp [avgL, marksAt_add_map_eq, hd]
              | cons b B ihB =>
                  intro d hnb hd
                  have hbl : b ≠ l := fun h => hnb (h ▸ List.mem_cons_self)
                  have hnb' : l ∉ B := fun h => hnb (List.mem_cons_of_mem b h)
                  simp only [avgL]
                  have hstep : ∀ m, avgL (fun d' => H0.κE * H0.yM (marksAt l (d' + Xs.map (l, ·)))) B (d + {(b, m)}) =
                      H0.κE * H0.yM Xs := fun m => ihB _ hnb' (by
                    unfold marksAt at hd ⊢; rw [Multiset.filter_add, Multiset.map_add, hd, zero_add]
                    simp [Multiset.filter_singleton, hbl])
                  simp_rw [hstep, freshAvg_const']
            induction e using Quot.inductionOn with
            | _ L => exact h0 L 0 hne (marksAt_zero l)
        | succ n ih =>
            intro e hne; simp only [fresh]
            have hstep : ∀ u ∈ U.erase l, fresh (U.erase l)
                (fun e' => avgMs (fun d => H0.κE * H0.yM (marksAt l d)) (Multiset.replicate j l + e')) n (e + {u}) =
                avgN (fun Xs => H0.κE * H0.yM Xs) j 0 := fun u hu =>
              ih (e + {u}) (by simp [hne, (Finset.mem_erase.1 hu).1.symm])
            unfold freshAvg
            rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (by exact_mod_cast hU1.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
      have hshift : ∀ n e, fresh (U.erase l) (avgMs (fun d => H0.κE * H0.yM (marksAt l d))) n (Multiset.replicate j l + e) =
          fresh (U.erase l) (fun e' => avgMs (fun d => H0.κE * H0.yM (marksAt l d)) (Multiset.replicate j l + e')) n e := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro e; simp only [fresh]; congr 1; funext u; rw [add_assoc, ih]
      rw [show Multiset.replicate j l = Multiset.replicate j l + 0 from (add_zero _).symm, hshift]
      exact hconst (R - j) 0 (by simp)
    · have hUe : U = {l} := by
        rw [Finset.not_nonempty_iff_eq_empty] at hU1
        rw [← Finset.insert_erase hl, hU1]; rfl
      subst hUe
      rw [fresh_singleton, zero_add]
      have hcard1 : (({l} : Finset Idx).card : ℝ) = 1 := by simp
      rw [hcard1, div_one, ENNReal.ofReal_one]
      have hbin1 : ∀ j ∈ Finset.range (R + 1), binW 1 R j = if j = R then 1 else 0 := fun j hj => by
        have hjR : j ≤ R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        unfold binW; rw [tsub_self]
        by_cases h : j = R
        · subst h; simp
        · rw [ite_eq_right h, zero_pow (by omega), mul_zero]
      rw [Finset.sum_congr rfl fun j hj => by rw [hbin1 j hj]]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true]
      rw [show Multiset.replicate R l = Multiset.replicate R l + 0 from (add_zero _).symm, avgMs_replicate_add]
      congr 1; funext Xs
      change avgL (fun d => H0.κE * H0.yM (marksAt l (d + Xs.map (l, ·)))) [] 0 = H0.κE * H0.yM Xs
      simp only [avgL]
      rw [marksAt_add_map_eq, ite_eq_left rfl, marksAt_zero, zero_add]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul]

/-- Geometric-series upper bound on `∑_{k ≥ k0} binW p S k` when `(S * p) / ((k0 + 1) * (1 - p)) < 1`! -/
theorem binW_tail_geom_le (p : ℝ≥0∞) (hp : p < 1) (S k0 : ℕ) (hk0 : k0 ≤ S)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr_ge : ∀ k, k0 ≤ k → k < S →
      ((S - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * (p.toReal / (1 - p.toReal)) ≤ r) :
    ∑ k ∈ (Finset.range (S + 1)).filter (k0 ≤ ·), binW p S k ≤
      binW p S k0 * ENNReal.ofReal (1 / (1 - r)) := by
  have hp_nt : p ≠ ⊤ := ne_top_of_lt (hp.trans ENNReal.one_lt_top)
  have h1p_pos : (0 : ℝ) < 1 - p.toReal := by
    have : p.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hp)
    linarith
  have hstep : ∀ j, k0 + j < S → binW p S (k0 + j + 1) ≤ binW p S (k0 + j) * ENNReal.ofReal r := fun j hj => by
    set k := k0 + j
    have hch : (k + 1) * S.choose (k + 1) = (S - k) * S.choose k := by
      have := Nat.choose_succ_right_eq S k; linarith
    have h1p_eq : (1 : ℝ≥0∞) - p = ENNReal.ofReal (1 - p.toReal) := by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hp_nt]
    have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_nt).symm
    have hsub : S - k = (S - (k + 1)) + 1 := by omega
    unfold binW
    have hk1_pos : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hk1_nt : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (ENNReal.mul_le_mul_iff_right hk1_pos hk1_nt).1 ?_
    calc ((k + 1 : ℕ) : ℝ≥0∞) * ((S.choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) * (1 - p) ^ (S - (k + 1)))
        = (((k + 1) * S.choose (k + 1) : ℕ) : ℝ≥0∞) * p ^ (k + 1) * (1 - p) ^ (S - (k + 1)) := by push_cast; ring
      _ = (((S - k) * S.choose k : ℕ) : ℝ≥0∞) * p ^ (k + 1) * (1 - p) ^ (S - (k + 1)) := by rw [hch]
      _ = (S.choose k : ℝ≥0∞) * p ^ k * (1 - p) ^ (S - (k + 1)) * (((S - k : ℕ) : ℝ≥0∞) * p) := by
          rw [pow_succ]; push_cast; ring
      _ ≤ (S.choose k : ℝ≥0∞) * p ^ k * (1 - p) ^ (S - (k + 1)) *
            (((k + 1 : ℕ) : ℝ≥0∞) * (1 - p) * ENNReal.ofReal r) := by
          refine mul_le_mul_right ?_ _
          calc ((S - k : ℕ) : ℝ≥0∞) * p
              = ENNReal.ofReal (((S - k : ℕ) : ℝ) * p.toReal) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hp_nt]
            _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (1 - p.toReal) * r) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hrg := hr_ge k (by omega) hj
                have hk1R : (0 : ℝ) < (k + 1 : ℕ) := by positivity
                have hmul := mul_le_mul_of_nonneg_left hrg (mul_nonneg hk1R.le h1p_pos.le)
                have hlhs : ((k + 1 : ℕ) : ℝ) * (1 - p.toReal) * (((S - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * (p.toReal / (1 - p.toReal))) =
                    ((S - k : ℕ) : ℝ) * p.toReal := by field_simp [hk1R.ne', h1p_pos.ne']
                linarith
            _ = ((k + 1 : ℕ) : ℝ≥0∞) * (1 - p) * ENNReal.ofReal r := by
                rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) h1p_pos.le),
                  ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← h1p_eq]
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * ((S.choose k : ℝ≥0∞) * p ^ k * (1 - p) ^ (S - k) * ENNReal.ofReal r) := by
          rw [hsub, pow_succ]; ring
  have hpow : ∀ j, k0 + j ≤ S → binW p S (k0 + j) ≤ binW p S k0 * ENNReal.ofReal (r ^ j) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        calc binW p S (k0 + j + 1) ≤ binW p S (k0 + j) * ENNReal.ofReal r := hstep j (by omega)
          _ ≤ (binW p S k0 * ENNReal.ofReal (r ^ j)) * ENNReal.ofReal r := mul_le_mul_left (ih (by omega)) _
          _ = binW p S k0 * ENNReal.ofReal (r ^ (j + 1)) := by
              rw [mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr0 j), pow_succ]
  have hbij : ∑ k ∈ (Finset.range (S + 1)).filter (k0 ≤ ·), binW p S k =
      ∑ j ∈ Finset.range (S - k0 + 1), binW p S (k0 + j) := by
    refine Finset.sum_bij (fun k _ => k - k0) (fun k hk => ?_) (fun a ha b hb h => ?_) (fun j hj => ?_) (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · refine ⟨k0 + j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      congr 1; omega
  rw [hbij]
  calc ∑ j ∈ Finset.range (S - k0 + 1), binW p S (k0 + j)
      ≤ ∑ j ∈ Finset.range (S - k0 + 1), binW p S k0 * ENNReal.ofReal (r ^ j) :=
        Finset.sum_le_sum fun j hj => hpow j (by have := Finset.mem_range.1 hj; omega)
    _ = binW p S k0 * ∑ j ∈ Finset.range (S - k0 + 1), ENNReal.ofReal (r ^ j) := (Finset.mul_sum ..).symm
    _ ≤ binW p S k0 * ENNReal.ofReal (1 / (1 - r)) := by
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg hr0 j)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [geom_sum_eq (ne_of_lt hr1)]
        have h1r : 0 < 1 - r := by linarith
        have hnum : 1 - r ^ (S - k0 + 1) ≤ 1 := by linarith [pow_nonneg hr0 (S - k0 + 1)]
        calc (r ^ (S - k0 + 1) - 1) / (r - 1) = (1 - r ^ (S - k0 + 1)) / (1 - r) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
          _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum h1r.le

/-- Exact Multinomial `n ≥ 6` upper bound on `fresh Finset.univ (avgMs (∑ l, 1_{k_l ≥ 6} * excFn x)) S 0`! -/
theorem fresh_ge6_excFn_le (hb1 : 1 ≤ subtreeHeight) {x : ℕ} (hx : (x : ℝ) < spaceReal)
    {b_star : ℝ≥0∞} (hb_lt1 : b_star < 1) (hB_le : budget 0 x ≤ (1 - b_star) ^ x)
    (S : ℕ) (hS8 : 8 ≤ S)
    {h6 h7 : ℝ≥0∞}
    (hh6 : avgN (fun Xs => H0.κE * H0.yM Xs - b_star) 6 0 +
      fresh (Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx))
        (avgMs (fun d => ∑ l ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx), H0.κE * H0.yM (marksAt l d)))
        (S - 6) 0 ≤ h6)
    (hh7 : avgN (fun Xs => H0.κE * H0.yM Xs) 7 0 +
      fresh (Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx))
        (avgMs (fun d => ∑ l ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx), H0.κE * H0.yM (marksAt l d)))
        (S - 7) 0 ≤ h7)
    (hh6_lt : h6 ≤ 1 - b_star) (hh7_lt : h7 ≤ 1 - b_star) :
    let pM := ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))
    fresh Finset.univ (avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0)) S 0 ≤
      (2 ^ subtreeHeight : ℝ≥0∞) *
        (budget 0 x * (binW pM S 6 * (1 - (1 - h6 / (1 - b_star)) ^ x) +
          binW pM S 7 * (1 - (1 - h7 / (1 - b_star)) ^ x)) +
         min (budget 0 x * ∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·), binW pM S k)
           ((x : ℝ≥0∞) * ∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
             binW pM S k * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
               fresh (Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx))
                 (avgMs (fun d => ∑ l ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx), H0.κE * H0.yM (marksAt l d)))
                 (S - k) 0))) := by
  intro pM
  set l0 : Idx := ⟨0, Nat.two_pow_pos _⟩ with hl0
  set U0 : Finset Idx := Finset.univ.erase l0 with hU0
  have hU0_ne : U0.Nonempty := by
    have hcard : 2 ≤ (Finset.univ : Finset Idx).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hb1)
    have hcard0 : 1 ≤ U0.card := by
      rw [hU0, Finset.card_erase_of_mem (Finset.mem_univ l0)]; omega
    exact Finset.card_pos.1 (by omega)
  have hcard_eq : (U0.card : ℝ) + 1 = ((2 ^ subtreeHeight : ℕ) : ℝ) := by
    rw [hU0, Finset.card_erase_of_mem (Finset.mem_univ l0), Finset.card_univ, Fintype.card_fin]
    have hpos : 1 ≤ 2 ^ subtreeHeight := Nat.one_le_two_pow
    exact_mod_cast Nat.sub_add_cancel hpos
  -- Step 1: Sum over `l : Idx` = `2^b * (single index l0)` by symmetry!
  have hsum_eq : (fun e : Multiset Idx =>
        avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0) e) =
      fun e => ∑ l : Idx, avgMs (fun d => if 6 ≤ (marksAt l d).card then excFn x d else 0) e :=
    funext fun e => avgMs_finset_sum Finset.univ _ e
  change fresh Finset.univ (fun e => avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0) e) S 0 ≤ _
  rw [hsum_eq, fresh_finset_sum Finset.univ Finset.univ_nonempty]
  have hequiv : ∀ (σ : Equiv.Perm Idx) (l : Idx) (d : Multiset View),
      (if 6 ≤ (marksAt (σ l) (d.map fun v => (σ v.1, v.2))).card then excFn x (d.map fun v => (σ v.1, v.2)) else 0) =
        if 6 ≤ (marksAt l d).card then excFn x d else 0 := fun σ l d => by
    rw [marksAt_map_perm, Equiv.symm_apply_apply, excFn_indexSymm x σ d]
  have hall_eq : ∀ l ∈ (Finset.univ : Finset Idx),
      fresh Finset.univ (avgMs (fun d => if 6 ≤ (marksAt l d).card then excFn x d else 0)) S 0 =
        fresh Finset.univ (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) S 0 := fun l _ =>
    fresh_univ_avgMs_equiv (f := fun l d => if 6 ≤ (marksAt l d).card then excFn x d else 0) hequiv l l0 S
  rw [Finset.sum_congr rfl hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  -- Step 2: Apply `fresh_insert_eq_bin` on `Finset.univ = insert l0 U0`!
  have hins : insert l0 U0 = Finset.univ := Finset.insert_erase (Finset.mem_univ l0)
  conv_lhs => arg 2; rw [← hins]
  rw [fresh_insert_eq_bin l0 U0 (Finset.notMem_erase l0 Finset.univ) hU0_ne _ S 0, hcard_eq]
  simp_rw [zero_add]
  refine mul_le_mul_right ?_ _
  -- Step 3: Split `k ∈ Finset.range (S + 1)` into `k < 6` (zero), `k = 6`, `k = 7`, `8 ≤ k`!
  have hk_zero : ∀ k < 6,
      fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) = 0 := by
    intro k hk
    have hgen : ∀ n e, l0 ∉ e →
        fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n (Multiset.replicate k l0 + e) = 0 := by
      intro n; induction n with
      | zero =>
          intro e hne; simp only [fresh]
          have hc : (Multiset.replicate k l0 + e).count l0 = k := by
            rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.2 hne, add_zero]
          rw [avgMs_congr_card l0 _ _ (fun _ => 0) (fun d hd => by rw [hd, hc]; exact ite_eq_right (by omega))]
          exact avgMs_le_const (fun _ => le_rfl) _ |>.antisymm bot_le
      | succ n ih =>
          intro e hne; simp only [fresh]
          have hstep : ∀ u ∈ U0, fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n
              (Multiset.replicate k l0 + e + {u}) = 0 := fun u hu => by
            rw [add_assoc]
            exact ih (e + {u}) (by simp [hne, (Finset.mem_erase.1 hu).1.symm])
          unfold freshAvg
          rw [Finset.sum_congr rfl hstep, Finset.sum_const_zero, mul_zero]
    simpa [add_zero] using hgen (S - k) 0 (by simp)
  have hinner_le : ∀ (k : ℕ) (hk : 6 ≤ k) (hval : ℝ≥0∞), hval ≤ 1 - b_star →
      avgN (fun Xs => H0.κE * H0.yM Xs - b_star) k 0 +
        fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0 ≤ hval →
      fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) ≤
        budget 0 x * (1 - (1 - hval / (1 - b_star)) ^ x) := by
    intro k _ hval hval_le hmean_le
    have h1b_pos : (1 : ℝ≥0∞) - b_star ≠ 0 := (tsub_pos_iff_lt.2 hb_lt1).ne'
    have h1b_nt : (1 : ℝ≥0∞) - b_star ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    set ψ : Multiset View → ℝ≥0∞ := fun d => min 1 ((price d - b_star) / (1 - b_star)) with hψ
    have hψ_le1 : ∀ d, ψ d ≤ 1 := fun d => min_le_left _ _
    have hpt_d : ∀ d, (if 6 ≤ (marksAt l0 d).card then excFn x d else 0) ≤
        budget 0 x * (1 - (1 - ψ d) ^ x) := fun d => by
      split_ifs
      · refine (excFn_le_budget_hinge hx hb_lt1 hB_le d).trans (mul_le_mul_right ?_ _)
        by_cases hle1 : (price d - b_star) / (1 - b_star) ≤ 1
        · rw [hψ]; dsimp only; rw [min_eq_right hle1]
        · have hge1 := le_of_not_ge hle1
          rw [hψ]; dsimp only; rw [min_eq_left hge1, tsub_eq_zero_of_le hge1, tsub_self]
      · exact bot_le
    have hstep1 : fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) ≤
        budget 0 x * (1 - (1 - fresh U0 (fun e => avgMs ψ (Multiset.replicate k l0 + e)) (S - k) 0) ^ x) := by
      have hshift : ∀ n e, fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n (Multiset.replicate k l0 + e) =
          fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) n e := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro e; simp only [fresh]; congr 1; funext u; rw [add_assoc, ih]
      conv_lhs => rw [show Multiset.replicate k l0 = Multiset.replicate k l0 + 0 from (add_zero _).symm, hshift]
      calc fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) (S - k) 0
          ≤ fresh U0 (fun e' => avgMs (fun d => budget 0 x * (1 - (1 - ψ d) ^ x)) (Multiset.replicate k l0 + e')) (S - k) 0 :=
            fresh_mono_fn U0 (fun e' => avgMs_mono_fn hpt_d _) (S - k) 0
        _ = budget 0 x * fresh U0 (fun e' => avgMs (fun d => 1 - (1 - ψ d) ^ x) (Multiset.replicate k l0 + e')) (S - k) 0 := by
            rw [← fresh_const_mul]
            refine congrArg (fun F => fresh U0 F (S - k) 0) (funext fun e' => ?_)
            induction e' using Quot.inductionOn with
            | _ L =>
              change avgMs (fun d => budget 0 x * (1 - (1 - ψ d) ^ x)) (Multiset.replicate k l0 + (L : Multiset Idx)) =
                budget 0 x * avgMs (fun d => 1 - (1 - ψ d) ^ x) (Multiset.replicate k l0 + (L : Multiset Idx))
              have hcoe : Multiset.replicate k l0 + (L : Multiset Idx) = ((List.replicate k l0 ++ L : List Idx) : Multiset Idx) := by
                rw [← Multiset.coe_replicate, Multiset.coe_add]
              rw [hcoe, avgMs_coe]; simp_rw [avgMs_coe]
              have hgen : ∀ (A : List Idx) (d : Multiset View),
                  avgL (fun d' => budget 0 x * (1 - (1 - ψ d') ^ x)) A d = budget 0 x * avgL (fun d' => 1 - (1 - ψ d') ^ x) A d := by
                intro A; induction A with
                | nil => intro _; rfl
                | cons a A ihA => intro d; simp only [avgL, ihA, freshAvg_mul]
              exact hgen _ 0
        _ ≤ budget 0 x * fresh U0 (fun e' => 1 - (1 - avgMs ψ (Multiset.replicate k l0 + e')) ^ x) (S - k) 0 :=
            mul_le_mul_right (fresh_mono_fn U0 (fun e' => avgMs_jensen_one_sub_pow x hψ_le1 _) (S - k) 0) _
        _ ≤ budget 0 x * (1 - (1 - fresh U0 (fun e' => avgMs ψ (Multiset.replicate k l0 + e')) (S - k) 0) ^ x) :=
            mul_le_mul_right (fresh_jensen_one_sub_pow U0 hU0_ne x (fun e' => avgMs_le_const hψ_le1 _) (S - k) 0) _
    refine hstep1.trans (mul_le_mul_right (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left ?_ 1) x) 1) _)
    -- Bound `fresh U0 (fun e' => avgMs ψ (replicate k l0 + e')) (S - k) 0 ≤ hval / (1 - b_star)`
    have hψ_le : ∀ d, ψ d ≤ (price d - b_star) / (1 - b_star) := fun d => min_le_right _ _
    have hdiv_le : ∀ n e, l0 ∉ e →
        fresh U0 (fun e' => avgMs ψ (Multiset.replicate k l0 + e')) n e ≤
        (avgN (fun Xs => H0.κE * H0.yM Xs - b_star) k 0 +
          fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n e) / (1 - b_star) := by
      intro n e hne
      have hpoint : ∀ e', l0 ∉ e' →
          avgMs ψ (Multiset.replicate k l0 + e') ≤
            (avgN (fun Xs => H0.κE * H0.yM Xs - b_star) k 0 +
              avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) e') / (1 - b_star) := fun e' hne' => by
        rw [avgMs_replicate_add]
        have hsub_pt : ∀ (Xs : Multiset (FTree → FLeaf)) (d : Multiset View), marksAt l0 d = 0 →
            ψ (d + Xs.map (l0, ·)) ≤
              ((H0.κE * H0.yM Xs - b_star) + ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) / (1 - b_star) := fun Xs d hd0 => by
          refine (hψ_le _).trans (ENNReal.div_le_div_right ?_ _)
          rw [price_add_single_idx l0 Xs d hd0, H0.price_decomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l0)]
          have hy0 : H0.yM (marksAt l0 d) = 0 := by
            rw [hd0]; unfold H0.yM
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Params.forsTrees_pos⟩) ?_
            simp [H0.φF, H0.CoverF, freshAvg]
          rw [hy0, mul_zero, zero_add]
          -- `(a + b) - c ≤ (a - c) + b`
          exact tsub_le_iff_right.2 (by
            calc H0.κE * H0.yM Xs + ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)
                ≤ ((H0.κE * H0.yM Xs - b_star) + b_star) + ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d) :=
                  add_le_add le_tsub_add le_rfl
              _ = _ := by ring)
        have hinner : ∀ Xs, avgMs (fun d => ψ (d + Xs.map (l0, ·))) e' ≤
            ((H0.κE * H0.yM Xs - b_star) + avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) e') / (1 - b_star) := fun Xs => by
          rw [ENNReal.add_div]
          have hcmul : ∀ (a : ℝ≥0∞) (g : Multiset View → ℝ≥0∞),
              avgMs (fun d => a + g d / (1 - b_star)) e' = a + avgMs g e' / (1 - b_star) := fun a g => by
            rw [avgMs_add_fn]
            congr 1
            · induction e' using Quot.inductionOn with
              | _ L =>
                change avgL (fun _ => a) L 0 = a
                have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => a) A d = a := by
                  intro A; induction A with
                  | nil => intro _; rfl
                  | cons _ A ihA => intro d; simp only [avgL, ihA, freshAvg_const']
                exact hgen L 0
            · simp only [div_eq_mul_inv]
              induction e' using Quot.inductionOn with
              | _ L =>
                change avgL (fun d => g d * (1 - b_star)⁻¹) L 0 = avgL g L 0 * (1 - b_star)⁻¹
                have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun d' => g d' * (1 - b_star)⁻¹) A d = avgL g A d * (1 - b_star)⁻¹ := by
                  intro A; induction A with
                  | nil => intro _; rfl
                  | cons _ A ihA =>
                      intro d; simp only [avgL, ihA]
                      rw [show (fun m => avgL g A (d + _) * (1 - b_star)⁻¹) = fun m => (1 - b_star)⁻¹ * avgL g A (d + _) from funext fun _ => mul_comm _ _,
                        freshAvg_mul, mul_comm]
                exact hgen L 0
          rw [← hcmul]
          have hc0 : e'.count l0 = 0 := Multiset.count_eq_zero.2 hne'
          have heq_f : avgMs (fun d => ψ (d + Xs.map (l0, ·))) e' =
              avgMs (fun d => if (marksAt l0 d).card = 0 then ψ (d + Xs.map (l0, ·)) else 0) e' :=
            avgMs_congr_card l0 e' _ _ fun d hd => by rw [hd, hc0, ite_eq_left rfl]
          rw [heq_f]
          refine avgMs_mono_fn (fun d => ?_) e'
          split_ifs with hd
          · rw [← ENNReal.add_div]
            exact hsub_pt Xs d (Multiset.card_eq_zero.1 hd)
          · exact bot_le
        refine (avgN_mono hinner k 0).trans (le_of_eq ?_)
        simp only [ENNReal.add_div, avgN_add, avgN_const]
        have hdiv_avgN : ∀ (g : Multiset (FTree → FLeaf) → ℝ≥0∞) (m : ℕ) (X : Multiset (FTree → FLeaf)),
            avgN (fun Xs => g Xs / (1 - b_star)) m X = avgN g m X / (1 - b_star) := fun g m => by
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
              intro X; simp only [avgN, ihm]; simp only [div_eq_mul_inv]
              rw [show (fun u => avgN g m (X + {u}) * (1 - b_star)⁻¹) = fun u => (1 - b_star)⁻¹ * avgN g m (X + {u}) from funext fun _ => mul_comm _ _,
                freshAvg_mul, mul_comm]
        rw [hdiv_avgN]
      have hgen_f : ∀ m e0, l0 ∉ e0 →
          fresh U0 (fun e' => avgMs ψ (Multiset.replicate k l0 + e')) m e0 ≤
            (avgN (fun Xs => H0.κE * H0.yM Xs - b_star) k 0 +
              fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) m e0) / (1 - b_star) := by
        intro m; induction m with
        | zero => intro e0 hne0; exact hpoint e0 hne0
        | succ m ihm =>
            intro e0 hne0; simp only [fresh]
            calc freshAvg U0 (fun u => fresh U0 (fun e' => avgMs ψ (Multiset.replicate k l0 + e')) m (e0 + {u}))
                ≤ freshAvg U0 (fun u => (avgN (fun Xs => H0.κE * H0.yM Xs - b_star) k 0 +
                    fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) m (e0 + {u})) / (1 - b_star)) :=
                  freshAvg_mono U0 fun u hu => ihm (e0 + {u}) (by simp [hne0, (Finset.mem_erase.1 hu).1.symm])
              _ = _ := by
                  simp only [div_eq_mul_inv]
                  rw [show (fun u => (avgN (fun Xs => H0.κE * H0.yM Xs - b_star) k 0 +
                        fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) m (e0 + {u})) * (1 - b_star)⁻¹) =
                      fun u => (1 - b_star)⁻¹ * (avgN (fun Xs => H0.κE * H0.yM Xs - b_star) k 0 +
                        fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) m (e0 + {u})) from funext fun _ => mul_comm _ _,
                    freshAvg_mul, freshAvg_add, freshAvg_const U0 hU0_ne, mul_comm]
      exact hgen_f n e hne
    exact (hdiv_le (S - k) 0 (by simp)).trans (ENNReal.div_le_div_right hmean_le _)
  -- Split `Finset.range (S + 1)` into `< 8` and `≥ 8`
  have hsplit8 : ∑ k ∈ Finset.range (S + 1),
        binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) =
      (∑ k ∈ (Finset.range (S + 1)).filter (· < 8),
        binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)) +
      (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
        binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (S + 1)) (· < 8)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [not_lt]
  rw [hsplit8]
  refine add_le_add ?_ (le_min ?_ ?_)
  · have hlt8 : (Finset.range (S + 1)).filter (· < 8) = Finset.range 8 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hlt8]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hk_zero 0 (by norm_num), hk_zero 1 (by norm_num), hk_zero 2 (by norm_num),
      hk_zero 3 (by norm_num), hk_zero 4 (by norm_num), hk_zero 5 (by norm_num)]
    simp only [mul_zero, zero_add]
    have h6_bd := hinner_le 6 le_rfl h6 hh6_lt hh6
    have h7_bd := hinner_le 7 (by norm_num) h7 hh7_lt
      ((add_le_add (avgN_mono (fun _ => tsub_le_self) 7 0) le_rfl).trans hh7)
    calc binW pM S 6 * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - 6) (Multiset.replicate 6 l0) +
          binW pM S 7 * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - 7) (Multiset.replicate 7 l0)
        ≤ binW pM S 6 * (budget 0 x * (1 - (1 - h6 / (1 - b_star)) ^ x)) +
          binW pM S 7 * (budget 0 x * (1 - (1 - h7 / (1 - b_star)) ^ x)) :=
          add_le_add (mul_le_mul_right h6_bd _) (mul_le_mul_right h7_bd _)
      _ = budget 0 x * (binW pM S 6 * (1 - (1 - h6 / (1 - b_star)) ^ x) +
          binW pM S 7 * (1 - (1 - h7 / (1 - b_star)) ^ x)) := by ring
  · -- First `k ≥ 8` bound: `excFn x d ≤ budget 0 x`
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hexc_le_B : ∀ d, (if 6 ≤ (marksAt l0 d).card then excFn x d else 0) ≤ budget 0 x := fun d => by
      split_ifs
      · exact (excFn_le_budget_hinge hx hb_lt1 hB_le d).trans (mul_le_of_le_one_right' tsub_le_self)
      · exact bot_le
    calc binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)
        ≤ binW pM S k * budget 0 x :=
          mul_le_mul_right (fresh_le_const U0 hU0_ne (avgMs_le_const hexc_le_B) _ _) _
      _ = budget 0 x * binW pM S k := mul_comm _ _
  · -- Second `k ≥ 8` bound: `excFn x d ≤ x * price d`
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hexc_le_xp : ∀ d, (if 6 ≤ (marksAt l0 d).card then excFn x d else 0) ≤ (x : ℝ≥0∞) * price d := fun d => by
      split_ifs
      · exact excFn_le_x_mul_price x d
      · exact bot_le
    have hshift : ∀ n e, fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n (Multiset.replicate k l0 + e) =
        fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) n e := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro e; simp only [fresh]; congr 1; funext u; rw [add_assoc, ih]
    have hprice_le : ∀ n e, l0 ∉ e →
        fresh U0 (fun e' => avgMs price (Multiset.replicate k l0 + e')) n e ≤
          avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n e := by
      have hpoint : ∀ e', l0 ∉ e' →
          avgMs price (Multiset.replicate k l0 + e') ≤
            avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
              avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) e' := fun e' hne' => by
        rw [avgMs_replicate_add]
        have hinner : ∀ Xs, avgMs (fun d => price (d + Xs.map (l0, ·))) e' ≤
            H0.κE * H0.yM Xs + avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) e' := fun Xs => by
          have hc0 : e'.count l0 = 0 := Multiset.count_eq_zero.2 hne'
          have heq_f : avgMs (fun d => price (d + Xs.map (l0, ·))) e' =
              avgMs (fun d => if (marksAt l0 d).card = 0 then price (d + Xs.map (l0, ·)) else 0) e' :=
            avgMs_congr_card l0 e' _ _ fun d hd => by rw [hd, hc0, ite_eq_left rfl]
          have hconst : ∀ (a : ℝ≥0∞), avgMs (fun _ => a) e' = a := fun a => by
            induction e' using Quot.inductionOn with
            | _ L =>
              change avgL (fun _ => a) L 0 = a
              have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => a) A d = a := by
                intro A; induction A with
                | nil => intro _; rfl
                | cons _ A ihA => intro d; simp only [avgL, ihA, freshAvg_const']
              exact hgen L 0
          rw [heq_f, ← hconst (H0.κE * H0.yM Xs), ← avgMs_add_fn]
          refine avgMs_mono_fn (fun d => ?_) e'
          split_ifs with hd
          · have hd0 : marksAt l0 d = 0 := Multiset.card_eq_zero.1 hd
            rw [price_add_single_idx l0 Xs d hd0, H0.price_decomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l0)]
            have hy0 : H0.yM (marksAt l0 d) = 0 := by
              rw [hd0]; unfold H0.yM
              refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Params.forsTrees_pos⟩) ?_
              simp [H0.φF, H0.CoverF, freshAvg]
            rw [hy0, mul_zero, zero_add]; exact le_rfl
          · exact bot_le
        refine (avgN_mono hinner k 0).trans (le_of_eq ?_)
        rw [avgN_add, avgN_const]
      intro n; induction n with
      | zero => intro e hne; exact hpoint e hne
      | succ n ihn =>
          intro e hne; simp only [fresh]
          calc freshAvg U0 (fun u => fresh U0 (fun e' => avgMs price (Multiset.replicate k l0 + e')) n (e + {u}))
              ≤ freshAvg U0 (fun u => avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
                  fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n (e + {u})) :=
                freshAvg_mono U0 fun u hu => ihn (e + {u}) (by simp [hne, (Finset.mem_erase.1 hu).1.symm])
            _ = _ := by rw [freshAvg_add, freshAvg_const U0 hU0_ne]
    have hfresh_le : fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) ≤
        (x : ℝ≥0∞) * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
          fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0) := by
      conv_lhs => rw [show Multiset.replicate k l0 = Multiset.replicate k l0 + 0 from (add_zero _).symm, hshift]
      calc fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) (S - k) 0
          ≤ fresh U0 (fun e' => avgMs (fun d => (x : ℝ≥0∞) * price d) (Multiset.replicate k l0 + e')) (S - k) 0 :=
            fresh_mono_fn U0 (fun e' => avgMs_mono_fn hexc_le_xp _) (S - k) 0
        _ = (x : ℝ≥0∞) * fresh U0 (fun e' => avgMs price (Multiset.replicate k l0 + e')) (S - k) 0 := by
            rw [← fresh_const_mul]
            refine congrArg (fun F => fresh U0 F (S - k) 0) (funext fun e' => ?_)
            induction e' using Quot.inductionOn with
            | _ L =>
              change avgMs (fun d => (x : ℝ≥0∞) * price d) (Multiset.replicate k l0 + (L : Multiset Idx)) =
                (x : ℝ≥0∞) * avgMs price (Multiset.replicate k l0 + (L : Multiset Idx))
              have hcoe : Multiset.replicate k l0 + (L : Multiset Idx) = ((List.replicate k l0 ++ L : List Idx) : Multiset Idx) := by
                rw [← Multiset.coe_replicate, Multiset.coe_add]
              rw [hcoe, avgMs_coe]; simp_rw [avgMs_coe]
              have hgen : ∀ (A : List Idx) (d : Multiset View),
                  avgL (fun d' => (x : ℝ≥0∞) * price d') A d = (x : ℝ≥0∞) * avgL price A d := by
                intro A; induction A with
                | nil => intro _; rfl
                | cons a A ihA => intro d; simp only [avgL, ihA, freshAvg_mul]
              exact hgen _ 0
        _ ≤ _ := mul_le_mul_right (hprice_le (S - k) 0 (by simp)) _
    calc binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)
        ≤ binW pM S k * ((x : ℝ≥0∞) * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0)) :=
          mul_le_mul_right hfresh_le _
      _ = (x : ℝ≥0∞) * (binW pM S k * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0)) := by ring

/-- Tighter `fresh_ge6_excFn_le` keeping `avgN` outside `1 - (1 - ...)^x` (eliminating Jensen's gap
on `Y_6` and `Y_7` and subtracting `b_star` on `k = 7` as well). -/
theorem fresh_ge6_excFn_le_exact (hb1 : 1 ≤ subtreeHeight) {x : ℕ} (hx : (x : ℝ) < spaceReal)
    {b_star : ℝ≥0∞} (hb_lt1 : b_star < 1) (hB_le : budget 0 x ≤ (1 - b_star) ^ x)
    (S : ℕ) (hS8 : 8 ≤ S)
    {meanRest : ℝ≥0∞}
    (hrest6 : fresh (Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx))
        (avgMs (fun d => ∑ l ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx), H0.κE * H0.yM (marksAt l d)))
        (S - 6) 0 ≤ meanRest)
    (hrest7 : fresh (Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx))
        (avgMs (fun d => ∑ l ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx), H0.κE * H0.yM (marksAt l d)))
        (S - 7) 0 ≤ meanRest) :
    let pM := ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))
    let fK (k : ℕ) := avgN (fun Xs =>
      1 - (1 - min 1 (((H0.κE * H0.yM Xs - b_star) + meanRest) / (1 - b_star))) ^ x) k 0
    fresh Finset.univ (avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0)) S 0 ≤
      (2 ^ subtreeHeight : ℝ≥0∞) *
        (budget 0 x * (binW pM S 6 * fK 6 + binW pM S 7 * fK 7) +
         min (budget 0 x * ∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·), binW pM S k)
           ((x : ℝ≥0∞) * ∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
             binW pM S k * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
               fresh (Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx))
                 (avgMs (fun d => ∑ l ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos _⟩ : Idx), H0.κE * H0.yM (marksAt l d)))
                 (S - k) 0))) := by
  intro pM fK
  set l0 : Idx := ⟨0, Nat.two_pow_pos _⟩ with hl0
  set U0 : Finset Idx := Finset.univ.erase l0 with hU0
  have hU0_ne : U0.Nonempty := by
    have hcard : 2 ≤ (Finset.univ : Finset Idx).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hb1)
    have hcard0 : 1 ≤ U0.card := by
      rw [hU0, Finset.card_erase_of_mem (Finset.mem_univ l0)]; omega
    exact Finset.card_pos.1 (by omega)
  have hcard_eq : (U0.card : ℝ) + 1 = ((2 ^ subtreeHeight : ℕ) : ℝ) := by
    rw [hU0, Finset.card_erase_of_mem (Finset.mem_univ l0), Finset.card_univ, Fintype.card_fin]
    have hpos : 1 ≤ 2 ^ subtreeHeight := Nat.one_le_two_pow
    exact_mod_cast Nat.sub_add_cancel hpos
  -- Swap `fresh U0` and `avgN`
  have hfresh_avgN : ∀ (n m : ℕ) (F : Multiset (FTree → FLeaf) → Multiset Idx → ℝ≥0∞)
      (X : Multiset (FTree → FLeaf)) (e : Multiset Idx),
      fresh U0 (fun e' => avgN (fun Xs => F Xs e') m X) n e =
        avgN (fun Xs => fresh U0 (F Xs) n e) m X := by
    intro n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ihn =>
        intro m F X e
        simp only [fresh]
        have hswap : ∀ (k : ℕ) (Y : Multiset (FTree → FLeaf)) (G : Idx → Multiset (FTree → FLeaf) → ℝ≥0∞),
            freshAvg U0 (fun u => avgN (G u) k Y) = avgN (fun Xs => freshAvg U0 (fun u => G u Xs)) k Y := by
          intro k; induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
              intro Y G; simp only [avgN]
              have hinner : ∀ u, freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun v => avgN (G u) k (Y + {v})) =
                  freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun v => avgN (G u) k (Y + {v})) := fun _ => rfl
              unfold freshAvg
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
              congr 1
              have h1 := ihk (Y + {v}) G
              unfold freshAvg at h1
              simpa only [Finset.mul_sum] using h1
        rw [← hswap m X (fun u Xs => fresh U0 (F Xs) n (e + {u}))]
        congr 1; funext u; exact ihn m F X (e + {u})
  -- Step 1 & 2: identical to `fresh_ge6_excFn_le`
  have hsum_eq : (fun e : Multiset Idx =>
        avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0) e) =
      fun e => ∑ l : Idx, avgMs (fun d => if 6 ≤ (marksAt l d).card then excFn x d else 0) e :=
    funext fun e => avgMs_finset_sum Finset.univ _ e
  change fresh Finset.univ (fun e => avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0) e) S 0 ≤ _
  rw [hsum_eq, fresh_finset_sum Finset.univ Finset.univ_nonempty]
  have hequiv : ∀ (σ : Equiv.Perm Idx) (l : Idx) (d : Multiset View),
      (if 6 ≤ (marksAt (σ l) (d.map fun v => (σ v.1, v.2))).card then excFn x (d.map fun v => (σ v.1, v.2)) else 0) =
        if 6 ≤ (marksAt l d).card then excFn x d else 0 := fun σ l d => by
    rw [marksAt_map_perm, Equiv.symm_apply_apply, excFn_indexSymm x σ d]
  have hall_eq : ∀ l ∈ (Finset.univ : Finset Idx),
      fresh Finset.univ (avgMs (fun d => if 6 ≤ (marksAt l d).card then excFn x d else 0)) S 0 =
        fresh Finset.univ (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) S 0 := fun l _ =>
    fresh_univ_avgMs_equiv (f := fun l d => if 6 ≤ (marksAt l d).card then excFn x d else 0) hequiv l l0 S
  rw [Finset.sum_congr rfl hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hins : insert l0 U0 = Finset.univ := Finset.insert_erase (Finset.mem_univ l0)
  conv_lhs => arg 2; rw [← hins]
  rw [fresh_insert_eq_bin l0 U0 (Finset.notMem_erase l0 Finset.univ) hU0_ne _ S 0, hcard_eq]
  simp_rw [zero_add]
  refine mul_le_mul_right ?_ _
  have hk_zero : ∀ k < 6,
      fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) = 0 := by
    intro k hk
    have hgen : ∀ n e, l0 ∉ e →
        fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n (Multiset.replicate k l0 + e) = 0 := by
      intro n; induction n with
      | zero =>
          intro e hne; simp only [fresh]
          have hc : (Multiset.replicate k l0 + e).count l0 = k := by
            rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.2 hne, add_zero]
          rw [avgMs_congr_card l0 _ _ (fun _ => 0) (fun d hd => by rw [hd, hc]; exact ite_eq_right (by omega))]
          exact avgMs_le_const (fun _ => le_rfl) _ |>.antisymm bot_le
      | succ n ih =>
          intro e hne; simp only [fresh]
          have hstep : ∀ u ∈ U0, fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n
              (Multiset.replicate k l0 + e + {u}) = 0 := fun u hu => by
            rw [add_assoc]
            exact ih (e + {u}) (by simp [hne, (Finset.mem_erase.1 hu).1.symm])
          unfold freshAvg
          rw [Finset.sum_congr rfl hstep, Finset.sum_const_zero, mul_zero]
    simpa [add_zero] using hgen (S - k) 0 (by simp)
  -- Per-`k` inner bound keeping `avgN` outside `1 - (1 - ...)^x`
  have hinner_exact : ∀ (k : ℕ),
      fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0 ≤ meanRest →
      fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) ≤
        budget 0 x * fK k := by
    intro k hrestk
    set ψ : Multiset View → ℝ≥0∞ := fun d => min 1 ((price d - b_star) / (1 - b_star)) with hψ
    have hψ_le1 : ∀ d, ψ d ≤ 1 := fun d => min_le_left _ _
    have hpt_d : ∀ d, (if 6 ≤ (marksAt l0 d).card then excFn x d else 0) ≤
        budget 0 x * (1 - (1 - ψ d) ^ x) := fun d => by
      split_ifs
      · refine (excFn_le_budget_hinge hx hb_lt1 hB_le d).trans (mul_le_mul_right ?_ _)
        by_cases hle1 : (price d - b_star) / (1 - b_star) ≤ 1
        · rw [hψ]; dsimp only; rw [min_eq_right hle1]
        · have hge1 := le_of_not_ge hle1
          rw [hψ]; dsimp only; rw [min_eq_left hge1, tsub_eq_zero_of_le hge1, tsub_self]
      · exact bot_le
    have hshift : ∀ n e, fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n (Multiset.replicate k l0 + e) =
        fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) n e := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro e; simp only [fresh]; congr 1; funext u; rw [add_assoc, ih]
    -- Bound for each fixed `Xs`
    have hψ_xs_le : ∀ (Xs : Multiset (FTree → FLeaf)) (n : ℕ) (e : Multiset Idx), l0 ∉ e →
        fresh U0 (fun e' => avgMs (fun d => ψ (d + Xs.map (l0, ·))) e') n e ≤
          ((H0.κE * H0.yM Xs - b_star) +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n e) / (1 - b_star) := by
      intro Xs
      have hpt_e : ∀ e', l0 ∉ e' →
          avgMs (fun d => ψ (d + Xs.map (l0, ·))) e' ≤
            ((H0.κE * H0.yM Xs - b_star) + avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) e') / (1 - b_star) := fun e' hne' => by
        rw [ENNReal.add_div]
        have hcmul : ∀ (a : ℝ≥0∞) (g : Multiset View → ℝ≥0∞),
            avgMs (fun d => a + g d / (1 - b_star)) e' = a + avgMs g e' / (1 - b_star) := fun a g => by
          rw [avgMs_add_fn]; congr 1
          · induction e' using Quot.inductionOn with
            | _ L =>
              change avgL (fun _ => a) L 0 = a
              have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => a) A d = a := by
                intro A; induction A with
                | nil => intro _; rfl
                | cons _ A ihA => intro d; simp only [avgL, ihA, freshAvg_const']
              exact hgen L 0
          · simp only [div_eq_mul_inv]
            induction e' using Quot.inductionOn with
            | _ L =>
              change avgL (fun d => g d * (1 - b_star)⁻¹) L 0 = avgL g L 0 * (1 - b_star)⁻¹
              have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun d' => g d' * (1 - b_star)⁻¹) A d = avgL g A d * (1 - b_star)⁻¹ := by
                intro A; induction A with
                | nil => intro _; rfl
                | cons _ A ihA =>
                    intro d; simp only [avgL, ihA]
                    rw [show (fun m => avgL g A (d + _) * (1 - b_star)⁻¹) = fun m => (1 - b_star)⁻¹ * avgL g A (d + _) from funext fun _ => mul_comm _ _,
                      freshAvg_mul, mul_comm]
              exact hgen L 0
        rw [← hcmul]
        have hc0 : e'.count l0 = 0 := Multiset.count_eq_zero.2 hne'
        rw [avgMs_congr_card l0 e' _ (fun d => if (marksAt l0 d).card = 0 then ψ (d + Xs.map (l0, ·)) else 0)
          (fun d hd => by rw [hd, hc0, ite_eq_left rfl])]
        refine avgMs_mono_fn (fun d => ?_) e'
        split_ifs with hd
        · rw [← ENNReal.add_div]
          have hd0 : marksAt l0 d = 0 := Multiset.card_eq_zero.1 hd
          refine (min_le_right _ _).trans (ENNReal.div_le_div_right ?_ _)
          rw [price_add_single_idx l0 Xs d hd0, H0.price_decomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l0)]
          have hy0 : H0.yM (marksAt l0 d) = 0 := by
            rw [hd0]; unfold H0.yM
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Params.forsTrees_pos⟩) ?_
            simp [H0.φF, H0.CoverF, freshAvg]
          rw [hy0, mul_zero, zero_add]
          exact tsub_le_iff_right.2 (by
            calc H0.κE * H0.yM Xs + ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)
                ≤ ((H0.κE * H0.yM Xs - b_star) + b_star) + ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d) :=
                  add_le_add le_tsub_add le_rfl
              _ = _ := by ring)
        · exact bot_le
      intro n; induction n with
      | zero => intro e hne; exact hpt_e e hne
      | succ n ihn =>
          intro e hne; simp only [fresh]
          calc freshAvg U0 (fun u => fresh U0 (fun e' => avgMs (fun d => ψ (d + Xs.map (l0, ·))) e') n (e + {u}))
              ≤ freshAvg U0 (fun u => ((H0.κE * H0.yM Xs - b_star) +
                  fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n (e + {u})) / (1 - b_star)) :=
                freshAvg_mono U0 fun u hu => ihn (e + {u}) (by simp [hne, (Finset.mem_erase.1 hu).1.symm])
            _ = _ := by
                simp only [div_eq_mul_inv]
                rw [show (fun u => ((H0.κE * H0.yM Xs - b_star) +
                      fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n (e + {u})) * (1 - b_star)⁻¹) =
                    fun u => (1 - b_star)⁻¹ * ((H0.κE * H0.yM Xs - b_star) +
                      fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n (e + {u})) from funext fun _ => mul_comm _ _,
                  freshAvg_mul, freshAvg_add, freshAvg_const U0 hU0_ne, mul_comm]
    conv_lhs => rw [show Multiset.replicate k l0 = Multiset.replicate k l0 + 0 from (add_zero _).symm, hshift]
    calc fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) (S - k) 0
        ≤ fresh U0 (fun e' => avgMs (fun d => budget 0 x * (1 - (1 - ψ d) ^ x)) (Multiset.replicate k l0 + e')) (S - k) 0 :=
          fresh_mono_fn U0 (fun e' => avgMs_mono_fn hpt_d _) (S - k) 0
      _ = budget 0 x * fresh U0 (fun e' => avgMs (fun d => 1 - (1 - ψ d) ^ x) (Multiset.replicate k l0 + e')) (S - k) 0 := by
          rw [← fresh_const_mul]
          refine congrArg (fun F => fresh U0 F (S - k) 0) (funext fun e' => ?_)
          induction e' using Quot.inductionOn with
          | _ L =>
            change avgMs (fun d => budget 0 x * (1 - (1 - ψ d) ^ x)) (Multiset.replicate k l0 + (L : Multiset Idx)) =
              budget 0 x * avgMs (fun d => 1 - (1 - ψ d) ^ x) (Multiset.replicate k l0 + (L : Multiset Idx))
            have hcoe : Multiset.replicate k l0 + (L : Multiset Idx) = ((List.replicate k l0 ++ L : List Idx) : Multiset Idx) := by
              rw [← Multiset.coe_replicate, Multiset.coe_add]
            rw [hcoe, avgMs_coe]; simp_rw [avgMs_coe]
            have hgen : ∀ (A : List Idx) (d : Multiset View),
                avgL (fun d' => budget 0 x * (1 - (1 - ψ d') ^ x)) A d = budget 0 x * avgL (fun d' => 1 - (1 - ψ d') ^ x) A d := by
              intro A; induction A with
              | nil => intro _; rfl
              | cons a A ihA => intro d; simp only [avgL, ihA, freshAvg_mul]
            exact hgen _ 0
      _ = budget 0 x * avgN (fun Xs => fresh U0 (fun e' => avgMs (fun d => 1 - (1 - ψ (d + Xs.map (l0, ·))) ^ x) e') (S - k) 0) k 0 := by
          congr 1
          have hrep : (fun e' => avgMs (fun d => 1 - (1 - ψ d) ^ x) (Multiset.replicate k l0 + e')) =
              fun e' => avgN (fun Xs => avgMs (fun d => 1 - (1 - ψ (d + Xs.map (l0, ·))) ^ x) e') k 0 :=
            funext fun e' => avgMs_replicate_add _ l0 k e'
          rw [hrep, hfresh_avgN]
      _ ≤ budget 0 x * fK k := by
          refine mul_le_mul_right (avgN_mono (fun Xs => ?_) k 0) _
          have hstep1 : fresh U0 (fun e' => avgMs (fun d => 1 - (1 - ψ (d + Xs.map (l0, ·))) ^ x) e') (S - k) 0 ≤
              1 - (1 - fresh U0 (fun e' => avgMs (fun d => ψ (d + Xs.map (l0, ·))) e') (S - k) 0) ^ x :=
            (fresh_mono_fn U0 (fun e' => avgMs_jensen_one_sub_pow x (fun d => hψ_le1 _) e') (S - k) 0).trans
              (fresh_jensen_one_sub_pow U0 hU0_ne x (fun e' => avgMs_le_const (fun d => hψ_le1 _) e') (S - k) 0)
          refine hstep1.trans (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left ?_ 1) x) 1)
          refine le_min (fresh_le_const U0 hU0_ne (fun e' => avgMs_le_const (fun d => hψ_le1 _) e') (S - k) 0) ?_
          exact (hψ_xs_le Xs (S - k) 0 (by simp)).trans (ENNReal.div_le_div_right (add_le_add le_rfl hrestk) _)
  -- Split `Finset.range (S + 1)` into `< 8` and `≥ 8` (identical tail to `fresh_ge6_excFn_le`)
  have hsplit8 : ∑ k ∈ Finset.range (S + 1),
        binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) =
      (∑ k ∈ (Finset.range (S + 1)).filter (· < 8),
        binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)) +
      (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
        binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (S + 1)) (· < 8)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [not_lt]
  rw [hsplit8]
  refine add_le_add ?_ (le_min ?_ ?_)
  · have hlt8 : (Finset.range (S + 1)).filter (· < 8) = Finset.range 8 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hlt8]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hk_zero 0 (by norm_num), hk_zero 1 (by norm_num), hk_zero 2 (by norm_num),
      hk_zero 3 (by norm_num), hk_zero 4 (by norm_num), hk_zero 5 (by norm_num)]
    simp only [mul_zero, zero_add]
    calc binW pM S 6 * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - 6) (Multiset.replicate 6 l0) +
          binW pM S 7 * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - 7) (Multiset.replicate 7 l0)
        ≤ binW pM S 6 * (budget 0 x * fK 6) + binW pM S 7 * (budget 0 x * fK 7) :=
          add_le_add (mul_le_mul_right (hinner_exact 6 hrest6) _) (mul_le_mul_right (hinner_exact 7 hrest7) _)
      _ = budget 0 x * (binW pM S 6 * fK 6 + binW pM S 7 * fK 7) := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hexc_le_B : ∀ d, (if 6 ≤ (marksAt l0 d).card then excFn x d else 0) ≤ budget 0 x := fun d => by
      split_ifs
      · exact (excFn_le_budget_hinge hx hb_lt1 hB_le d).trans (mul_le_of_le_one_right' tsub_le_self)
      · exact bot_le
    calc binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)
        ≤ binW pM S k * budget 0 x :=
          mul_le_mul_right (fresh_le_const U0 hU0_ne (avgMs_le_const hexc_le_B) _ _) _
      _ = budget 0 x * binW pM S k := mul_comm _ _
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hexc_le_xp : ∀ d, (if 6 ≤ (marksAt l0 d).card then excFn x d else 0) ≤ (x : ℝ≥0∞) * price d := fun d => by
      split_ifs
      · exact excFn_le_x_mul_price x d
      · exact bot_le
    have hshift : ∀ n e, fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) n (Multiset.replicate k l0 + e) =
        fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) n e := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro e; simp only [fresh]; congr 1; funext u; rw [add_assoc, ih]
    have hprice_le : ∀ n e, l0 ∉ e →
        fresh U0 (fun e' => avgMs price (Multiset.replicate k l0 + e')) n e ≤
          avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n e := by
      have hpoint : ∀ e', l0 ∉ e' →
          avgMs price (Multiset.replicate k l0 + e') ≤
            avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
              avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) e' := fun e' hne' => by
        rw [avgMs_replicate_add]
        have hinner : ∀ Xs, avgMs (fun d => price (d + Xs.map (l0, ·))) e' ≤
            H0.κE * H0.yM Xs + avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d)) e' := fun Xs => by
          have hc0 : e'.count l0 = 0 := Multiset.count_eq_zero.2 hne'
          have heq_f : avgMs (fun d => price (d + Xs.map (l0, ·))) e' =
              avgMs (fun d => if (marksAt l0 d).card = 0 then price (d + Xs.map (l0, ·)) else 0) e' :=
            avgMs_congr_card l0 e' _ _ fun d hd => by rw [hd, hc0, ite_eq_left rfl]
          have hconst : ∀ (a : ℝ≥0∞), avgMs (fun _ => a) e' = a := fun a => by
            induction e' using Quot.inductionOn with
            | _ L =>
              change avgL (fun _ => a) L 0 = a
              have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => a) A d = a := by
                intro A; induction A with
                | nil => intro _; rfl
                | cons _ A ihA => intro d; simp only [avgL, ihA, freshAvg_const']
              exact hgen L 0
          rw [heq_f, ← hconst (H0.κE * H0.yM Xs), ← avgMs_add_fn]
          refine avgMs_mono_fn (fun d => ?_) e'
          split_ifs with hd
          · have hd0 : marksAt l0 d = 0 := Multiset.card_eq_zero.1 hd
            rw [price_add_single_idx l0 Xs d hd0, H0.price_decomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l0)]
            have hy0 : H0.yM (marksAt l0 d) = 0 := by
              rw [hd0]; unfold H0.yM
              refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Params.forsTrees_pos⟩) ?_
              simp [H0.φF, H0.CoverF, freshAvg]
            rw [hy0, mul_zero, zero_add]; exact le_rfl
          · exact bot_le
        refine (avgN_mono hinner k 0).trans (le_of_eq ?_)
        rw [avgN_add, avgN_const]
      intro n; induction n with
      | zero => intro e hne; exact hpoint e hne
      | succ n ihn =>
          intro e hne; simp only [fresh]
          calc freshAvg U0 (fun u => fresh U0 (fun e' => avgMs price (Multiset.replicate k l0 + e')) n (e + {u}))
              ≤ freshAvg U0 (fun u => avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
                  fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) n (e + {u})) :=
                freshAvg_mono U0 fun u hu => ihn (e + {u}) (by simp [hne, (Finset.mem_erase.1 hu).1.symm])
            _ = _ := by rw [freshAvg_add, freshAvg_const U0 hU0_ne]
    have hfresh_le : fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0) ≤
        (x : ℝ≥0∞) * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
          fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0) := by
      conv_lhs => rw [show Multiset.replicate k l0 = Multiset.replicate k l0 + 0 from (add_zero _).symm, hshift]
      calc fresh U0 (fun e' => avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0) (Multiset.replicate k l0 + e')) (S - k) 0
          ≤ fresh U0 (fun e' => avgMs (fun d => (x : ℝ≥0∞) * price d) (Multiset.replicate k l0 + e')) (S - k) 0 :=
            fresh_mono_fn U0 (fun e' => avgMs_mono_fn hexc_le_xp _) (S - k) 0
        _ = (x : ℝ≥0∞) * fresh U0 (fun e' => avgMs price (Multiset.replicate k l0 + e')) (S - k) 0 := by
            rw [← fresh_const_mul]
            refine congrArg (fun F => fresh U0 F (S - k) 0) (funext fun e' => ?_)
            induction e' using Quot.inductionOn with
            | _ L =>
              change avgMs (fun d => (x : ℝ≥0∞) * price d) (Multiset.replicate k l0 + (L : Multiset Idx)) =
                (x : ℝ≥0∞) * avgMs price (Multiset.replicate k l0 + (L : Multiset Idx))
              have hcoe : Multiset.replicate k l0 + (L : Multiset Idx) = ((List.replicate k l0 ++ L : List Idx) : Multiset Idx) := by
                rw [← Multiset.coe_replicate, Multiset.coe_add]
              rw [hcoe, avgMs_coe]; simp_rw [avgMs_coe]
              have hgen : ∀ (A : List Idx) (d : Multiset View),
                  avgL (fun d' => (x : ℝ≥0∞) * price d') A d = (x : ℝ≥0∞) * avgL price A d := by
                intro A; induction A with
                | nil => intro _; rfl
                | cons a A ihA => intro d; simp only [avgL, ihA, freshAvg_mul]
              exact hgen _ 0
        _ ≤ _ := mul_le_mul_right (hprice_le (S - k) 0 (by simp)) _
    calc binW pM S k * fresh U0 (avgMs (fun d => if 6 ≤ (marksAt l0 d).card then excFn x d else 0)) (S - k) (Multiset.replicate k l0)
        ≤ binW pM S k * ((x : ℝ≥0∞) * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0)) :=
          mul_le_mul_right hfresh_le _
      _ = (x : ℝ≥0∞) * (binW pM S k * (avgN (fun Xs => H0.κE * H0.yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, H0.κE * H0.yM (marksAt l d))) (S - k) 0)) := by ring

end Round2Tools

end leanSphincs.Security.Unified
