module

public import Proof.Qrpm.Support
public import Proof.Quantum.Games.Observe
public import Proof.Qrpm.Assembly.PathsRounds

@[expose] public section

/-!
# The bad mass of the structural mask

The mask of `Paths.table` asks the `h` cells of all structural rounds to be distinct. For uniform
round outputs `y` and uniform `(π, k, k')` this fails with probability at most
`R² / |X| + R² |X| / (|X × Z| - 1)`, `R` the number of rounds (`maskBad_le`;
`maskBad_le_keccak`: `R² (2^-1088 + 2^-511)`).

1. The rate entering round `r` (`xp M y r`, its `k` cell) is a function of `y` alone. First
   rounds of distinct positions enter at distinct first blocks (`Paths.cell_head_ne`); a later
   round enters at the previous round's output rate, a coordinate of `y` read nowhere else, plus a
   block of children's labels. So the entering rates collide with probability at most `R² / |X|`
   (`avg_xp_not_injective`).
2. With distinct entering rates, `k` at them is a masked table of its own (`ktable`) whose values
   are the capacities entering `π` (`cap_entr`); reparametrizing, `π` is evaluated at fixed distinct
   points (`avg_k_bad`).
3. Two fixed distinct points of a uniform permutation give the same capacity after `k'` with
   probability at most `|X| / (|X × Z| - 1)` (`avg_perm_gcap_le`, the swap argument of
   `Sponge.card_filter_mem_mul_le`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Paths

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

/-! ## Generic estimates -/

section Generic

theorem avg_flag_eq_card {T : Type} [Fintype T] (P : T → Prop) [DecidablePred P] :
    avg (fun t ↦ flag (P t)) = (Fintype.card T : ℝ≥0∞)⁻¹ * (Finset.univ.filter P).card := by
  rw [avg]
  congr 1
  have := sum_flag_mul P fun _ ↦ 1
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [this, Fintype.card_subtype]

/-- **One coordinate against a function of the others.** -/
theorem avg_flag_coord_eq {J W : Type} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
    [Nonempty W] (a : J) (g : (J → W) → W)
    (hg : ∀ y x, g (Function.update y a x) = g y) :
    avg (fun y : J → W ↦ flag (y a = g y)) = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  let e : (J → W) × W ≃ (J → W) × W :=
    { toFun := fun p ↦ (Function.update p.1 a p.2, p.1 a)
      invFun := fun p ↦ (Function.update p.1 a p.2, p.1 a)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have h1 : avg (fun p : (J → W) × W ↦ flag (p.1 a = g p.1)) =
      avg (fun y : J → W ↦ flag (y a = g y)) := by
    rw [avg_prod]
    exact avg_congr fun y ↦ avg_const (T := W) (flag (y a = g y))
  rw [← h1, ← avg_equiv e, avg_prod]
  refine (avg_congr fun y ↦ ?_).trans (avg_const _)
  change avg (fun x ↦ flag ((Function.update y a x) a = g (Function.update y a x))) = _
  simp only [Function.update_self, hg]
  exact avg_flag_point (g y)

/-- A union over ordered pairs. -/
theorem avg_not_injective_le {J T W : Type} [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (f : T → J → W) {δ : ℝ≥0∞}
    (hp : ∀ a b : J, a ≠ b → avg (fun t ↦ flag (f t a = f t b)) ≤ δ) :
    avg (fun t ↦ flag (¬Function.Injective (f t))) ≤ (Fintype.card J : ℝ≥0∞) ^ 2 * δ := by
  have hq (x : J × J) : avg (fun t ↦ flag (x.1 ≠ x.2 ∧ f t x.1 = f t x.2)) ≤ δ := by
    by_cases e : x.1 = x.2
    · exact (avg_le fun t ↦ by rw [flag_false fun h ↦ h.1 e]).trans zero_le
    · exact (avg_mono fun t ↦ flag_mono fun h ↦ h.2).trans (hp _ _ e)
  have h := avg_flag_list (Finset.univ : Finset (J × J)).toList _ hq
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at h
  refine le_trans (avg_mono fun t ↦ flag_mono fun ht ↦ ?_) h
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.mp ht
  exact ⟨(a, b), Finset.mem_toList.mpr (Finset.mem_univ _), n, e⟩

/-- The capacity after `k'`. -/
def gcap {X Z : Type} [Add Z] (k' : X → Z) (o : X × Z) : Z := o.2 + k' o.1

theorem card_gcap_fiber {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
    (k' : X → Z) (C : Z) :
    (Finset.univ.filter fun o : X × Z ↦ gcap k' o = C).card ≤ Fintype.card X := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    fun o ho o' ho' e ↦ ?_
  have h1 : gcap k' o = C := (Finset.mem_filter.mp (Finset.mem_coe.mp ho)).2
  have h2 : gcap k' o' = C := (Finset.mem_filter.mp (Finset.mem_coe.mp ho')).2
  unfold gcap at h1 h2
  refine Prod.ext e ?_
  rw [e] at h1
  exact add_right_cancel (h1.trans h2.symm)

/-- **Two distinct points of a uniform permutation meet after `k'`** with probability at most
`|X| / (|X × Z| - 1)`. -/
theorem avg_perm_gcap_le {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [AddCommGroup Z] (k' : X → Z) {ι ι' : X × Z} (hne : ι ≠ ι')
    (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (gcap k' (π ι) = gcap k' (π ι'))) ≤
      (Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have key := card_filter_mem_mul_le (Finset.univ : Finset (Equiv.Perm (X × Z))) {ι'}
    (q := ι) (by simpa using hne) (fun π ↦ Finset.univ.filter fun o ↦ gcap k' o = gcap k' (π ι'))
    (Fintype.card X) (fun _ _ _ _ ↦ Finset.mem_univ _)
    (fun π _ σ hσ ↦ by rw [hσ ι' (Finset.mem_singleton_self _)])
    (fun π _ ↦ card_gcap_fiber k' _)
  simp only [Finset.card_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_univ] at key
  rw [avg_flag_eq_card]
  set n := (Finset.univ.filter fun π : Equiv.Perm (X × Z) ↦ gcap k' (π ι) = gcap k' (π ι')).card
  have hd : ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card (X × Z) - 1 := by omega
    exact_mod_cast this.ne'
  have hc : (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card (Equiv.Perm (X × Z)) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hk : (n : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) ≤
      (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) * Fintype.card X := by exact_mod_cast key
  have hn : (n : ℝ≥0∞) ≤ (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) * Fintype.card X *
      ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl (ENNReal.natCast_ne_top _))).mpr hk
  calc (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞)⁻¹ * n
      ≤ (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) * Fintype.card X *
            ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) := mul_le_mul_right hn _
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc (by simp), one_mul]

end Generic

variable [Params] (M : Mat)

/-! ## The entering rates -/

/-- The rate entering round `j` of `s`: a function of the coordinates alone. -/
def xpAt (y : Round → X) (s : Position) : ℕ → X
  | 0 => (bl M y s).getD 0 0
  | j + 1 => yAt y s j + (bl M y s).getD (j + 1) 0

theorem entr_fst (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) (s : Position) (j : ℕ) :
    (entr M π k k' y s j).1 = xpAt M y s j := by
  cases j <;> rfl

/-- The `k` cell of a round. -/
def xp (y : Round → X) (r : Round) : X := xpAt M y r.1.1 r.1.2.val

/-- The round before a later round. -/
def prevR (r : Round) (_h : r.1.2.val ≠ 0) : Round :=
  ⟨(r.1.1, ⟨r.1.2.val - 1, by have := r.1.2.isLt; omega⟩), by have := r.2; simp; omega⟩

theorem prevR_ne_lastR (r : Round) (h : r.1.2.val ≠ 0) (c : Position) : prevR r h ≠ lastR c := by
  intro e
  have e1 := congrArg (fun r : Round ↦ r.1.1) e
  have e2 := congrArg (fun r : Round ↦ r.1.2.val) e
  simp only [prevR, lastR] at e1 e2
  subst e1
  have := r.2
  omega

theorem lab_update {a : Round} (ha : ∀ c, a ≠ lastR c) (y : Round → X) (x : X) :
    lab M (Function.update y a x) = lab M y := by
  funext c
  simp only [lab, Function.update_of_ne (ha c).symm]

theorem bl_update {a : Round} (ha : ∀ c, a ≠ lastR c) (y : Round → X) (x : X) (s : Position) :
    bl M (Function.update y a x) s = bl M y s := by
  rw [bl, bl, lab_update M ha]

theorem yAt_update {a : Round} (y : Round → X) (x : X) (s : Position) (j : ℕ)
    (h : ∀ hj : j < nBlk s, a ≠ ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), hj⟩) :
    yAt (Function.update y a x) s j = yAt y s j := by
  unfold yAt
  split_ifs with hj
  · exact Function.update_of_ne (h hj).symm _ _
  · rfl

theorem xp_update (r : Round) (hr : r.1.2.val ≠ 0) (r' : Round) (hne : r' ≠ r) (y : Round → X)
    (x : X) : xp M (Function.update y (prevR r hr) x) r' = xp M y r' := by
  have ha : ∀ c, prevR r hr ≠ lastR c := prevR_ne_lastR r hr
  obtain ⟨⟨s', j', hj'⟩, h'⟩ := r'
  cases j' with
  | zero => simp only [xp, xpAt, bl_update M ha]
  | succ j =>
    simp only [xp, xpAt, bl_update M ha]
    rw [yAt_update y x s' j fun hj e ↦ hne ?_]
    obtain ⟨⟨s, i, hi⟩, hs⟩ := r
    simp only [prevR, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
    simp only at hr
    omega

theorem xp_prev (r : Round) (hr : r.1.2.val ≠ 0) (y : Round → X) :
    xp M y r = y (prevR r hr) + (bl M y r.1.1).getD r.1.2.val 0 := by
  obtain ⟨⟨s, i, hi⟩, h⟩ := r
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp only at hr; omega⟩
  simp only [xp, xpAt, yAt, prevR, dite_eq_left (show j < nBlk s by simp only at h; omega)]
  rfl

theorem getD_zero_eq_of {l l' : List X} (hl : l ≠ []) (hl' : l' ≠ [])
    (h : l.getD 0 0 = l'.getD 0 0) : l.head? = l'.head? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => cases l' with
    | nil => exact absurd rfl hl'
    | cons b l' => simpa using h

theorem bl_ne_nil (y : Round → X) (s : Position) : bl M y s ≠ [] := by
  intro h
  have := length_bl M y s
  rw [h] at this
  exact absurd this (nBlk_pos s).ne

theorem avg_xp_pair {r r' : Round} (hne : r ≠ r') :
    avg (fun y : Round → X ↦ flag (xp M y r = xp M y r')) ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
  by_cases hr : r.1.2.val = 0
  · by_cases hr' : r'.1.2.val = 0
    · refine (avg_le fun y ↦ ?_).trans zero_le
      rw [flag_false]
      intro e
      have hs : r.1.1 ≠ r'.1.1 := fun hs ↦ hne (Subtype.ext (Prod.ext hs (Fin.ext (hr.trans hr'.symm))))
      obtain ⟨⟨s, i, hi⟩, h⟩ := r
      obtain ⟨⟨s', i', hi'⟩, h'⟩ := r'
      simp only at hr hr' hs
      subst hr hr'
      exact cell_head_ne M.P M.P M.ots M.ots M.fts M.fts hs (lab M y) (lab M y)
        (getD_zero_eq_of (bl_ne_nil M y s) (bl_ne_nil M y s') e)
    · have := avg_flag_coord_eq (prevR r' hr')
        (fun y ↦ xp M y r - (bl M y r'.1.1).getD r'.1.2.val 0) fun y x ↦ by
          simp only [xp_update M r' hr' r hne, bl_update M (prevR_ne_lastR r' hr')]
      refine le_of_eq (Eq.trans (avg_congr fun y ↦ congrArg flag (propext ?_)) this)
      rw [xp_prev M r' hr', eq_comm, eq_sub_iff_add_eq]
  · have := avg_flag_coord_eq (prevR r hr)
      (fun y ↦ xp M y r' - (bl M y r.1.1).getD r.1.2.val 0) fun y x ↦ by
        simp only [xp_update M r hr r' (Ne.symm hne), bl_update M (prevR_ne_lastR r hr)]
    refine le_of_eq (Eq.trans (avg_congr fun y ↦ congrArg flag (propext ?_)) this)
    rw [xp_prev M r hr, eq_sub_iff_add_eq]

/-- **The entering rates collide with probability at most `R² / |X|`.** -/
theorem avg_xp_not_injective :
    avg (fun y : Round → X ↦ flag (¬Function.Injective (xp M y))) ≤
      (Fintype.card Round : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ :=
  avg_not_injective_le (fun y ↦ xp M y) fun _ _ h ↦ avg_xp_pair M h

/-! ## Reparametrizing `k` -/

variable (π : Equiv.Perm (X × Z)) (k' : X → Z) (y : Round → X)

/-- The capacity entering round `r` before `k`, from the capacities `c` entering `π` earlier. -/
def zpOf (r : Round) (c : Round → Z) : Z :=
  if h : r.1.2.val = 0 then 0 else gcap k' (π (xp M y (prevR r h), c (prevR r h)))

/-- **`k` at the entering rates as a masked table**; its values are the capacities entering `π`. -/
noncomputable def ktable : MaskTable Round X Z where
  cell r _ := xp M y r
  off r c := zpOf M π k' y r c
  pre r' r := rk r' < rk r
  wf := (measure rk).wf
  dep r c c' h := by
    refine ⟨rfl, ?_⟩
    unfold zpOf
    split_ifs with h0
    · rfl
    · rw [h _ (by simp only [rk, prevR]; omega)]

theorem entr_snd (k : X → Z) (s : Position) :
    ∀ j (hj : j < nBlk s), (entr M π k k' y s j).2 + k (xpAt M y s j) =
      (ktable M π k' y).tab k ⟨(s, ⟨j, by have := nBlk_le s; omega⟩), hj⟩
  | 0, hj => by
    rw [MaskTable.tab_eq]
    simp only [ktable, zpOf, dite_true]
    rfl
  | j + 1, hj => by
    rw [MaskTable.tab_eq]
    have ih := entr_snd k s j (by omega)
    simp only [ktable, zpOf, show j + 1 ≠ 0 from Nat.succ_ne_zero j, dite_false]
    change cap π k k' (entr M π k k' y s j) + _ = _
    rw [cap, mid, entr_fst, ih]
    rfl

theorem cap_entr (k : X → Z) (r : Round) :
    cap π k k' (entr M π k k' y r.1.1 r.1.2.val) =
      gcap k' (π (xp M y r, (ktable M π k' y).tab k r)) := by
  rw [cap, mid, entr_fst, entr_snd M π k' y k r.1.1 r.1.2.val r.2]
  rfl

/-- The mask after reparametrizing `k`: `π` at the fixed points `(xp r, c r)`. -/
def InjC (c : Round → Z) : Prop :=
  Function.Injective fun r ↦ gcap k' (π (xp M y r, c r))

theorem avg_k_bad (hA : Function.Injective (xp M y)) :
    avg (fun k : X → Z ↦ flag (¬(table M π k k').Inj y)) =
      avg (fun c : Round → Z ↦ flag (¬InjC M π k' y c)) := by
  have hk : ∀ k : X → Z, (table M π k k').Inj y ↔ InjC M π k' y ((ktable M π k' y).tab k) :=
    fun k ↦ by
      change Function.Injective (fun r : Round ↦ cap π k k' (entr M π k k' y r.1.1 r.1.2.val)) ↔ _
      simp only [cap_entr]
      rfl
  have hI : ∀ c, (ktable M π k' y).Inj c := fun _ ↦ hA
  have e := (ktable M π k' y).avg_mask fun c _ ↦ flag (¬InjC M π k' y c)
  simp only [flag_true (hI _), one_mul, avg_const] at e
  rw [e]
  exact avg_congr fun k ↦ by rw [hk]

/-! ## The bound -/

theorem avg_perm_InjC (hA : Function.Injective (xp M y)) (c : Round → Z)
    (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬InjC M π k' y c)) ≤
      (Fintype.card Round : ℝ≥0∞) ^ 2 *
        ((Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) :=
  by
  refine avg_not_injective_le (T := Equiv.Perm (X × Z)) (fun π r ↦ gcap k' (π (xp M y r, c r)))
    fun a b h ↦ ?_
  have hab : (xp M y a, c a) ≠ (xp M y b, c b) := fun e ↦ h (hA (congrArg Prod.fst e))
  exact avg_perm_gcap_le k' hab h2

/-- **The bad mass of the structural mask.** -/
theorem maskBad_le (h2 : 2 ≤ Fintype.card (X × Z)) :
    maskBad M ≤ (Fintype.card Round : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
      (Fintype.card Round : ℝ≥0∞) ^ 2 *
        ((Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  set B := (Fintype.card Round : ℝ≥0∞) ^ 2 *
    ((Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)
  have reorder : maskBad M = avg fun y : Round → X ↦ avg fun k' : X → Z ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ flag (¬(table M π k k').Inj y) := by
    rw [maskBad]
    calc _ = avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun y : Round → X ↦
            avg fun k' : X → Z ↦ flag (¬(table M π k k').Inj y) :=
          avg_congr fun π ↦ avg_congr fun k ↦ avg_comm _
      _ = avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun k : X → Z ↦
            avg fun k' : X → Z ↦ flag (¬(table M π k k').Inj y) :=
          avg_congr fun π ↦ avg_comm _
      _ = avg fun y : Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦
            avg fun k' : X → Z ↦ flag (¬(table M π k k').Inj y) := avg_comm _
      _ = avg fun y : Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
            avg fun k : X → Z ↦ flag (¬(table M π k k').Inj y) :=
          avg_congr fun y ↦ avg_congr fun π ↦ avg_comm _
      _ = _ := avg_congr fun y ↦ avg_comm _
  rw [reorder]
  have hy : ∀ y : Round → X, (avg fun k' : X → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
      avg fun k : X → Z ↦ flag (¬(table M π k k').Inj y)) ≤
        flag (¬Function.Injective (xp M y)) + B := fun y ↦ by
    by_cases hA : Function.Injective (xp M y)
    · refine le_add_left (avg_le fun k' ↦ ?_)
      calc (avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ flag (¬(table M π k k').Inj y))
          = avg fun π : Equiv.Perm (X × Z) ↦ avg fun c : Round → Z ↦ flag (¬InjC M π k' y c) :=
            avg_congr fun π ↦ avg_k_bad M π k' y hA
        _ = avg fun c : Round → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦ flag (¬InjC M π k' y c) :=
            avg_comm _
        _ ≤ B := avg_le fun c ↦ avg_perm_InjC M k' y hA c h2
    · rw [flag_true hA]
      refine le_add_right (avg_le fun k' ↦ avg_le fun π ↦ avg_le fun k ↦ ?_)
      by_cases hb : (table M π k k').Inj y <;> simp [hb]
  calc _ ≤ avg fun y : Round → X ↦ flag (¬Function.Injective (xp M y)) + B := avg_mono hy
    _ ≤ _ := by
        rw [avg_add, avg_const]
        exact add_le_add (avg_xp_not_injective M) le_rfl

end leanSphincs.QuantumGame.Qrpm.Paths
