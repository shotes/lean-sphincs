module

public import Proof.Quantum.Stopped.Basic

@[expose] public section

/-!
# The stopped scan on fresh tables

A table `g` produces the transcript `tr` of the stopped scan of `ds` iff `tr` has the shape of a
stopped scan of `ds` and `g` fits every entry of `tr`, rejected ones included (`grindR_eq_iff`).
Hence, on a uniformly fresh table, a producible transcript has probability `|Y|^(-k)`, `k` the
number of visited cells (`freshLaw_grindR`), these probabilities sum to one (`sum_freshLaw`), and
programming a table on the visited cells reproduces the transcript (`grindR_program`) while
leaving every other cell untouched (`program_of_not_mem`).
-/

namespace leanSphincs.QuantumGame.Stopped.Couple

variable {D Y : Type}

/-- The shape of a stopped scan of `ds`: the cells follow `ds`, every entry but the last is
rejected, and the last is accepted or exhausts `ds`. -/
def ScanShape (hit : Y → Bool) : List D → List (D × Y) → Prop
  | [], [] => True
  | d :: ds, p :: tr => p.1 = d ∧ if hit p.2 = true then tr = [] else ScanShape hit ds tr
  | _, _ => False

/-- **A transcript is produced by exactly the tables that fit it**, if it has the right shape. -/
theorem grindR_eq_iff (hit : Y → Bool) (g : D → Y) (ds : List D) (tr : List (D × Y)) :
    grindR hit g ds = tr ↔ ScanShape hit ds tr ∧ ∀ p ∈ tr, g p.1 = p.2 := by
  induction ds generalizing tr with
  | nil => cases tr <;> simp [grindR, ScanShape]
  | cons d ds ih =>
    cases tr with
    | nil => simp [grindR, ScanShape]
    | cons p tr =>
      obtain ⟨x, y⟩ := p
      simp only [grindR, List.cons.injEq, Prod.mk.injEq, ScanShape, List.forall_mem_cons]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
        · cases hh : hit (g d)
          · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ((ih tr).1 h).1
          · simp only [hh, ↓reduceIte] at h ⊢
            exact h.symm
        · cases hh : hit (g d)
          · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
            exact ((ih tr).1 h).2
          · simp only [hh, ↓reduceIte] at h
            subst h
            simp
      · rintro ⟨⟨rfl, hs⟩, hg, hall⟩
        subst hg
        refine ⟨⟨rfl, rfl⟩, ?_⟩
        cases hh : hit (g x)
        · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          exact (ih tr).2 ⟨hs, hall⟩
        · simp only [hh, ↓reduceIte] at hs ⊢
          exact hs.symm

theorem scanShape_grindR (hit : Y → Bool) (g : D → Y) (ds : List D) :
    ScanShape hit ds (grindR hit g ds) :=
  ((grindR_eq_iff hit g ds _).1 rfl).1

theorem grindR_fits (hit : Y → Bool) (g : D → Y) (ds : List D) :
    ∀ p ∈ grindR hit g ds, g p.1 = p.2 :=
  ((grindR_eq_iff hit g ds _).1 rfl).2

/-- The cells of a transcript of the right shape lie in the scanned list. -/
theorem ScanShape.mem {hit : Y → Bool} {ds : List D} {tr : List (D × Y)}
    (h : ScanShape hit ds tr) {p : D × Y} (hp : p ∈ tr) : p.1 ∈ ds := by
  induction ds generalizing tr with
  | nil => cases tr <;> simp_all [ScanShape]
  | cons d ds ih =>
    cases tr with
    | nil => simp at hp
    | cons q tr =>
      simp only [ScanShape] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [h.1]
      · cases hh : hit q.2
        · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
          exact List.mem_cons_of_mem _ (ih h.2 hp)
        · simp only [hh, ↓reduceIte] at h
          simp [h.2] at hp

variable [DecidableEq D]

/-- The visited cells of a transcript. -/
def scanCells (tr : List (D × Y)) : Finset D := (tr.map Prod.fst).toFinset

theorem mem_scanCells {tr : List (D × Y)} {d : D} : d ∈ scanCells tr ↔ ∃ p ∈ tr, p.1 = d := by
  simp [scanCells]

theorem lookup_isSome_iff (tr : List (D × Y)) (d : D) :
    (tr.lookup d).isSome ↔ d ∈ scanCells tr := by
  induction tr with
  | nil => simp [scanCells]
  | cons q tr ih =>
    obtain ⟨x, y⟩ := q
    by_cases hd : d = x
    · subst hd
      simp [List.lookup, scanCells]
    · have : (d == x) = false := by simpa using hd
      simp only [List.lookup, this]
      rw [ih]
      simp [scanCells, hd]

theorem lookup_eq_none {tr : List (D × Y)} {d : D} (h : d ∉ scanCells tr) : tr.lookup d = none :=
  Option.not_isSome_iff_eq_none.mp fun hs ↦ h ((lookup_isSome_iff tr d).1 hs)

/-- On a transcript fitted by `g`, the lookup of a visited cell is its value under `g`. -/
theorem lookup_of_fits {g : D → Y} {tr : List (D × Y)} (h : ∀ p ∈ tr, g p.1 = p.2) {d : D}
    (hd : d ∈ scanCells tr) : tr.lookup d = some (g d) := by
  induction tr with
  | nil => simp [scanCells] at hd
  | cons q tr ih =>
    obtain ⟨x, y⟩ := q
    simp only [List.forall_mem_cons] at h
    by_cases hdx : d = x
    · subst hdx
      simp [List.lookup, h.1]
    · have : (d == x) = false := by simpa using hdx
      simp only [List.lookup, this]
      exact ih h.2 (by simpa [scanCells, hdx] using hd)

/-- **Programming leaves unvisited cells untouched.** -/
theorem program_of_not_mem {tr : List (D × Y)} (f : D → Y) {d : D} (h : d ∉ scanCells tr) :
    program tr f d = f d := by
  simp [program, lookup_eq_none h]

/-- Programming the transcript of `g` writes `g` on the visited cells. -/
theorem program_of_mem (hit : Y → Bool) (g f : D → Y) (ds : List D) {d : D}
    (h : d ∈ scanCells (grindR hit g ds)) : program (grindR hit g ds) f d = g d := by
  simp [program, lookup_of_fits (grindR_fits hit g ds) h]

/-- **Programming reproduces the whole transcript**, every rejected trial included. -/
theorem grindR_program (hit : Y → Bool) (g f : D → Y) (ds : List D) :
    grindR hit (program (grindR hit g ds) f) ds = grindR hit g ds := by
  refine (grindR_eq_iff hit _ ds _).2 ⟨scanShape_grindR hit g ds, fun p hp ↦ ?_⟩
  rw [program_of_mem hit g f ds (mem_scanCells.2 ⟨p, hp, rfl⟩)]
  exact grindR_fits hit g ds p hp

variable [Fintype D] [Fintype Y] [DecidableEq Y]

/-- **The fresh law of a transcript**: the fraction of tables on which the scan produces it. -/
noncomputable def freshLaw (hit : Y → Bool) (ds : List D) (tr : List (D × Y)) : ℝ :=
  ((Finset.univ.filter fun g : D → Y ↦ grindR hit g ds = tr).card : ℝ) /
    (Fintype.card Y : ℝ) ^ Fintype.card D

/-- A transcript no table produces has fresh probability zero. -/
theorem freshLaw_of_forall_ne {hit : Y → Bool} {ds : List D} {tr : List (D × Y)}
    (h : ∀ g : D → Y, grindR hit g ds ≠ tr) : freshLaw hit ds tr = 0 := by
  simp [freshLaw, Finset.filter_eq_empty_iff.2 fun g _ ↦ h g]

/-- **A produced transcript has fresh probability `|Y|^(-k)`**, `k` its number of visited
cells. -/
theorem freshLaw_grindR [Nonempty Y] (hit : Y → Bool) (g₀ : D → Y) (ds : List D) :
    freshLaw hit ds (grindR hit g₀ ds) =
      ((Fintype.card Y : ℝ) ^ (scanCells (grindR hit g₀ ds)).card)⁻¹ := by
  set tr := grindR hit g₀ ds
  set S := scanCells tr
  set N : ℝ := (Fintype.card Y : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : (Finset.univ.filter fun g : D → Y ↦ grindR hit g ds = tr) =
      Finset.univ.filter fun g : D → Y ↦ ∀ d ∈ S, g d = g₀ d := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [grindR_eq_iff]
    constructor
    · rintro ⟨-, h⟩ d hd
      obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hd
      rw [h p hp, grindR_fits hit g₀ ds p hp]
    · intro h
      refine ⟨scanShape_grindR hit g₀ ds, fun p hp ↦ ?_⟩
      rw [h p.1 (mem_scanCells.2 ⟨p, hp, rfl⟩), grindR_fits hit g₀ ds p hp]
  let F : D → Y → ℝ := fun d y ↦ if d ∈ S then (if y = g₀ d then 1 else 0) else 1
  have hprod : ∀ g : D → Y, ∏ d, F d (g d) = if ∀ d ∈ S, g d = g₀ d then 1 else 0 := by
    intro g
    by_cases h : ∀ d ∈ S, g d = g₀ d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      refine Finset.prod_eq_one fun d _ ↦ ?_
      by_cases hd : d ∈ S <;> simp [F, hd, h d]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      push Not at h
      obtain ⟨d, hd, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [F, hd, hne])
  have hcard : ((Finset.univ.filter fun g : D → Y ↦ ∀ d ∈ S, g d = g₀ d).card : ℝ) *
      N ^ S.card = N ^ Fintype.card D := by
    rw [Finset.natCast_card_filter]
    simp_rw [← hprod]
    rw [← Fintype.prod_sum]
    have hs : ∀ d, ∑ y, F d y = if d ∈ S then 1 else N := by
      intro d
      by_cases hd : d ∈ S <;> simp [F, hd, N]
    simp_rw [hs]
    have hS : N ^ S.card = ∏ d, if d ∈ S then N else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [hS, ← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    by_cases hd : d ∈ S <;> simp [hd]
  rw [freshLaw, hf, ← hcard]
  have hpow : N ^ S.card ≠ 0 := pow_ne_zero _ hN
  have hc : ((Finset.univ.filter fun g : D → Y ↦ ∀ d ∈ S, g d = g₀ d).card : ℝ) ≠ 0 := by
    intro h0
    have := hcard
    rw [h0, zero_mul] at this
    exact pow_ne_zero _ hN this.symm
  field_simp

/-- **The fresh law is a probability distribution** on the producible transcripts. -/
theorem sum_freshLaw [Nonempty Y] (hit : Y → Bool) (ds : List D) :
    ∑ tr ∈ Finset.univ.image (fun g : D → Y ↦ grindR hit g ds), freshLaw hit ds tr = 1 := by
  have hN : ((Fintype.card Y : ℝ) ^ Fintype.card D) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h := Finset.card_eq_sum_card_image (fun g : D → Y ↦ grindR hit g ds) Finset.univ
  simp only [freshLaw, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hN, ← Nat.cast_sum, ← h, Finset.card_univ, Fintype.card_fun]
  push_cast
  rfl

end leanSphincs.QuantumGame.Stopped.Couple
