module

public import Proof.Qrpm.Assembly.EligiblePerm
public import Proof.Qrpm.Assembly.LoadKeccak
public import Proof.Qrpm.Assembly.GraphTarget

@[expose] public section

/-!
# `H_msg` labels incident to the structural hardwire

The structural rounds of `Paths.table` read `h` at their cells `hwH` (the hardwired `h` rows of
the frozen table), `k` at their entering rates `hwK` and `k'` at their middle rates `hwK'`. An
`H_msg` label is *incident* to cell sets `Hh, Hk, Hk'` (`Hit`) when its `h` cell, its input rate
or its middle rate lies in them. This file bounds, for one public pair, the probability that **two**
given labels are both incident to the structural rows, over uniform round outputs `y` and uniform
`(π, k, k')` (no mask, no conditioning on `π`):

* **Eligibility** (`Elig`, `xp_ne_hmIn`): a structural input starts with `P ‖ ADRS`, an `H_msg`
  input with its 20-byte randomizer. A label whose randomizer bytes are not the structural
  parameter `M.P` never enters at a structural first block, for every `y`. At most one base per
  request is not eligible (`card_not_elig_le`).
* A later round enters at the previous round's output rate plus a block of other coordinates, so
  an eligible label's input rate is an entering rate for at most `R / |X|` of `y`
  (`avg_mem_hwK_le`, `R` the number of rounds).
* At distinct entering rates `k` at them is the masked table `ktable`; reparametrizing, every round
  enters `π` at a fixed point `(xp r, c r)` and the two labels at `(x₁, k x₁)`, `(x₂, k x₂)` with
  `k x₁, k x₂` uniform and independent of `c` (`avg_incX_pair`). Each pair of rounds then costs
  `avg_meet_pair`: `|Z|^-2 + 5 |Z| / (|X × Z| - 1)`.
* `avg_pair_le`: two eligible labels with distinct rates are both incident for at most
  `2 R / |X| + R² (|Z|^-2 + 5 |Z| / (|X × Z| - 1))`, besides colliding entering rates.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

open Model Spec Private QuantumBridge Keccak Paths
open leanSphincs.Security leanSphincs.Security.Graph

/-! ## Incidence of labels to cell sets -/

/-- **A label incident to cell sets**: its `h` cell, input rate (`k` cell) or middle rate
(`k'` cell) lies in `Hh`, `Hk`, `Hk'`. A predicate, not a `Finset` of the `2^480` labels. -/
def Hit (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) (Hh : Finset Z)
    (Hk Hk' : Finset X) (d : Lab) : Prop :=
  capCell k k' π (hmIn P root d) ∈ Hh ∨ (hmIn P root d).1 ∈ Hk ∨
    rateOut k π (hmIn P root d) ∈ Hk'

/-- A label enters `π` at its input rate and `k` there (zero capacity). -/
theorem hit_iff {P root : Bytes} (hp : P.length = N) (hr : root.length = N) {k k' : X → Z}
    {π : Equiv.Perm (X × Z)} {Hh : Finset Z} {Hk Hk' : Finset X} {d : Lab} :
    Hit P root k k' π Hh Hk Hk' d ↔
      gcap k' (π ((hmIn P root d).1, k (hmIn P root d).1)) ∈ Hh ∨ (hmIn P root d).1 ∈ Hk ∨
        (π ((hmIn P root d).1, k (hmIn P root d).1)).1 ∈ Hk' := by
  have h0 := hmIn_snd hp hr d
  unfold Hit capCell rateOut gcap
  rw [h0, zero_add]

/-! ## Eligible bases -/

section params

variable [Params] (M : Mat)

/-- **Eligible bases**: the randomizer bytes are not the structural parameter. -/
def Elig (b : Stopped.Base) : Prop := Spec.be N b.toNat ≠ bytesLE hashBytes M.P

instance (b : Stopped.Base) : Decidable (Elig M b) :=
  inferInstanceAs (Decidable (_ ≠ _))

theorem take_addr (P root : Bytes) (m : Req) (b : Stopped.Base) :
    (Stopped.addr P root m b).take 20 = Spec.be N b.toNat := by
  rw [Stopped.addr, Quantum.Windows.hmsgInput, List.append_assoc, List.append_assoc,
    List.append_assoc, List.take_left' (Stopped.length_be_word _)]

theorem take_cell (s : Position) (v : CanonicalGraphLabels) :
    (canonicalGraphInput M.P M.ots M.fts s v).take 20 = bytesLE hashBytes M.P := by
  rw [canonicalGraphInput, tweakableHashInput, List.append_assoc,
    List.take_left' (length_bytesP _)]

/-- **At most one base per request is not eligible.** -/
theorem card_not_elig_le : #(univ.filter fun b : Stopped.Base ↦ ¬Elig M b) ≤ 1 := by
  refine Finset.card_le_one.mpr fun b hb b' hb' ↦ ?_
  have e₁ : Spec.be N b.toNat = bytesLE hashBytes M.P := not_not.mp (mem_filter.mp hb).2
  have e₂ : Spec.be N b'.toNat = bytesLE hashBytes M.P := not_not.mp (mem_filter.mp hb').2
  have e : Spec.be N b.toNat = Spec.be N b'.toNat := e₁.trans e₂.symm
  have hlt (c : Stopped.Base) : c.toNat < 256 ^ N :=
    lt_of_lt_of_eq c.isLt (by norm_num [N])
  exact BitVec.eq_of_toNat_eq (Quantum.Layout.be_inj (hlt b) (hlt b') e)

/-- The rate entering a first round is the first block of the structural input. -/
theorem xp_first (y : Round → X) (r : Round) (h0 : r.1.2.val = 0) :
    xp M y r = blockOf (Quantum.Layout.firstBlock padFirst
      (canonicalGraphInput M.P M.ots M.fts r.1.1 (lab M y))) := by
  obtain ⟨⟨s, j, hj⟩, h⟩ := r
  simp only at h0
  subst h0
  change (bl M y s).getD 0 0 = _
  rw [bl, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, head_blocks]
  rfl

/-- **An eligible label never enters at a structural first block**, for every `y`. -/
theorem xp_ne_hmIn {P root : Bytes} (hp : P.length = N) (hr : root.length = N) {m : Req}
    {b : Stopped.Base} (hb : Elig M b) (y : Round → X) (r : Round) (h0 : r.1.2.val = 0) :
    xp M y r ≠ (hmIn P root (m, b)).1 := by
  intro e
  have hh : (hmIn P root (m, b)).1 =
      blockOf (Quantum.Layout.firstBlock padFirst (Stopped.addr P root m b)) :=
    congrArg Prod.fst (firstState_eq padFirst (Stopped.addr P root m b))
  rw [xp_first M y r h0, hh] at e
  have fb := GraphTarget.blockOf_inj (Quantum.Layout.length_firstBlock _ _)
    (Quantum.Layout.length_firstBlock _ _) e
  have t := Quantum.Layout.take_eq_of_firstBlock_eq (k := 20) (by norm_num)
    (by rw [length_cell]; omega) (by rw [Stopped.length_addr hp hr]; omega) fb
  rw [take_cell, take_addr] at t
  exact hb t.symm

/-! ## The structural cells -/

/-- The structural `h` cells. -/
noncomputable def hwH (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) : Finset Z :=
  univ.image fun r : Round ↦ (table M π k k').cell r y

/-- The structural entering rates (`k` rows). -/
noncomputable def hwK (y : Round → X) : Finset X := univ.image (xp M y)

/-- The structural middle rates (`k'` rows). -/
noncomputable def hwK' (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) : Finset X :=
  univ.image fun r : Round ↦ (mid π k (entr M π k k' y r.1.1 r.1.2.val)).1

/-- **An eligible rate is a structural entering rate** for at most `R / |X|` of `y`. -/
theorem avg_mem_hwK_le {x : X} (hx : ∀ y r, r.1.2.val = 0 → xp M y r ≠ x) :
    avg (fun y : Round → X ↦ flag (x ∈ hwK M y)) ≤
      (Fintype.card Round : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hp : ∀ r : Round, avg (fun y : Round → X ↦ flag (xp M y r = x)) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
    intro r
    by_cases hr : r.1.2.val = 0
    · exact (avg_le fun y ↦ by rw [flag_false (hx y r hr)]).trans zero_le
    · have := avg_flag_coord_eq (prevR r hr)
        (fun y ↦ x - (bl M y r.1.1).getD r.1.2.val 0) fun y x' ↦ by
          simp only [bl_update M (prevR_ne_lastR r hr)]
      refine le_of_eq (Eq.trans (avg_congr fun y ↦ congrArg flag (propext ?_)) this)
      rw [xp_prev M r hr, eq_sub_iff_add_eq]
  have h := avg_flag_list (Θ := Round → X) (univ : Finset Round).toList
    (fun r y ↦ xp M y r = x) hp
  rw [Finset.length_toList, Finset.card_univ] at h
  refine le_trans (avg_mono fun y ↦ flag_mono fun hm ↦ ?_) h
  obtain ⟨r, -, hr⟩ := mem_image.mp hm
  exact ⟨r, Finset.mem_toList.mpr (mem_univ r), hr⟩

/-- The state after `π` of a round, in the reparametrized coordinates of `k`. -/
theorem mid_entr (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) (r : Round) :
    mid π k (entr M π k k' y r.1.1 r.1.2.val) = π (xp M y r, (ktable M π k' y).tab k r) := by
  rw [mid, entr_fst, entr_snd M π k' y k r.1.1 r.1.2.val r.2]
  rfl

/-- **A rate incident to the structural rows**: its `h` cell, the rate itself or its middle rate. -/
def IncX (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) (x : X) : Prop :=
  gcap k' (π (x, k x)) ∈ hwH M π k k' y ∨ x ∈ hwK M y ∨ (π (x, k x)).1 ∈ hwK' M π k k' y

/-- A label incident to the structural rows has an incident input rate. -/
theorem incX_of_hit {P root : Bytes} (hp : P.length = N) (hr : root.length = N)
    {π : Equiv.Perm (X × Z)} {k k' : X → Z} {y : Round → X} {d : Lab}
    (h : Hit P root k k' π (hwH M π k k' y) (hwK M y) (hwK' M π k k' y) d) :
    IncX M π k k' y (hmIn P root d).1 :=
  (hit_iff hp hr).mp h

/-- Off the entering rates, an incident rate meets a round at its reparametrized entry. -/
theorem meet_of_incX {π : Equiv.Perm (X × Z)} {k k' : X → Z} {y : Round → X} {x : X}
    (hx : x ∉ hwK M y) (h : IncX M π k k' y x) :
    ∃ r, Meet π k' (x, k x) (xp M y r, (ktable M π k' y).tab k r) := by
  rcases h with h | h | h
  · obtain ⟨r, -, e⟩ := mem_image.mp h
    refine ⟨r, Or.inr ?_⟩
    rw [← cap_entr M π k' y k r]
    exact e.symm
  · exact absurd h hx
  · obtain ⟨r, -, e⟩ := mem_image.mp h
    refine ⟨r, Or.inl ?_⟩
    rw [← mid_entr M π k k' y r]
    exact e.symm

theorem two_le_card_state : 2 ≤ Fintype.card (X × Z) := by
  rw [Fintype.card_prod, card_rate, card_capacity, ← pow_add]
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 1088 + 512)

/-- **Two distinct rates off the entering rates are both incident** for at most `R² meetCost`
of `(π, k', k)`, at distinct entering rates. -/
theorem avg_incX_pair (y : Round → X) (hA : Function.Injective (xp M y)) {x₁ x₂ : X}
    (hx : x₁ ≠ x₂) (h₁ : x₁ ∉ hwK M y) (h₂ : x₂ ∉ hwK M y) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
        flag (IncX M π k k' y x₁ ∧ IncX M π k k' y x₂)) ≤
      (Fintype.card Round : ℝ≥0∞) ^ 2 * meetCost X Z := by
  let G : Equiv.Perm (X × Z) → (X → Z) → (Round → Z) → Z → Z → ℝ≥0∞ := fun π k' c u₁ u₂ ↦
    flag (∃ rr : Round × Round, Meet π k' (x₁, u₁) (xp M y rr.1, c rr.1) ∧
      Meet π k' (x₂, u₂) (xp M y rr.2, c rr.2))
  have hne (x : X) (hx : x ∉ hwK M y) (r : Round) : xp M y r ≠ x := fun e ↦
    hx (mem_image.mpr ⟨r, mem_univ r, e⟩)
  -- pointwise: the incidence is a meeting at the reparametrized entries
  have h1 (π : Equiv.Perm (X × Z)) (k' k : X → Z) :
      flag (IncX M π k k' y x₁ ∧ IncX M π k k' y x₂) ≤
        G π k' ((ktable M π k' y).tab k) (k x₁) (k x₂) := flag_mono fun h ↦ by
    obtain ⟨r₁, e₁⟩ := meet_of_incX M h₁ h.1
    obtain ⟨r₂, e₂⟩ := meet_of_incX M h₂ h.2
    exact ⟨(r₁, r₂), e₁, e₂⟩
  -- reparametrize `k` at the entering rates
  have h2 (π : Equiv.Perm (X × Z)) (k' : X → Z) :
      avg (fun k : X → Z ↦ G π k' ((ktable M π k' y).tab k) (k x₁) (k x₂)) =
        avg fun c : Round → Z ↦ avg fun k : X → Z ↦ G π k' c (k x₁) (k x₂) := by
    have hI : ∀ c, (ktable M π k' y).Inj c := fun _ ↦ hA
    have e := (ktable M π k' y).avg_mask fun c H ↦ G π k' c (H x₁) (H x₂)
    simp only [flag_true (hI _), one_mul] at e
    rw [← e]
    refine avg_congr fun c ↦ avg_congr fun k ↦ ?_
    have f₁ : (ktable M π k' y).fillV c k x₁ = k x₁ :=
      MaskTable.fill_of_forall_ne fun r ↦ hne x₁ h₁ r
    have f₂ : (ktable M π k' y).fillV c k x₂ = k x₂ :=
      MaskTable.fill_of_forall_ne fun r ↦ hne x₂ h₂ r
    rw [f₁, f₂]
  -- for fixed entries, union over the pairs of rounds
  have h3 (c : Round → Z) (u₁ u₂ : Z) :
      avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ G π k' c u₁ u₂) ≤
        (Fintype.card Round : ℝ≥0∞) ^ 2 * meetCost X Z := by
    have hq : (x₁, u₁) ≠ (x₂, u₂) := fun e ↦ hx (congrArg Prod.fst e)
    have hp (x : X) (hx : x ∉ hwK M y) (u : Z) (r : Round) : (x, u) ≠ (xp M y r, c r) :=
      fun e ↦ hne x hx r (congrArg Prod.fst e).symm
    exact avg_meet_union (fun r : Round ↦ (xp M y r, c r)) hq (hp x₁ h₁ u₁) (hp x₂ h₂ u₂)
      two_le_card_state
  calc _ ≤ avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
          G π k' ((ktable M π k' y).tab k) (k x₁) (k x₂)) :=
        avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦ h1 π k' k
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun c : Round → Z ↦
          avg fun k : X → Z ↦ G π k' c (k x₁) (k x₂)) :=
        avg_congr fun π ↦ avg_congr fun k' ↦ h2 π k'
    _ = avg (fun c : Round → Z ↦ avg fun k : X → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun k' : X → Z ↦ G π k' c (k x₁) (k x₂)) := by
        calc _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun c : Round → Z ↦
                avg fun k' : X → Z ↦ avg fun k : X → Z ↦ G π k' c (k x₁) (k x₂)) :=
              avg_congr fun π ↦ avg_comm _
          _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun c : Round → Z ↦
                avg fun k : X → Z ↦ avg fun k' : X → Z ↦ G π k' c (k x₁) (k x₂)) :=
              avg_congr fun π ↦ avg_congr fun c ↦ avg_comm _
          _ = avg (fun c : Round → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
                avg fun k : X → Z ↦ avg fun k' : X → Z ↦ G π k' c (k x₁) (k x₂)) := avg_comm _
          _ = _ := avg_congr fun c ↦ avg_comm _
    _ ≤ _ := avg_le fun c ↦ avg_le fun k ↦ h3 c (k x₁) (k x₂)

/-- **For one `y`**: two distinct rates are both incident, at distinct entering rates, for at most
the indicators of their being entering rates plus `R² meetCost`. -/
theorem avg_pair_y (y : Round → X) {x₁ x₂ : X} (hx : x₁ ≠ x₂) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
        flag (Function.Injective (xp M y) ∧ IncX M π k k' y x₁ ∧ IncX M π k k' y x₂)) ≤
      flag (x₁ ∈ hwK M y) + flag (x₂ ∈ hwK M y) +
        (Fintype.card Round : ℝ≥0∞) ^ 2 * meetCost X Z := by
  by_cases hA : Function.Injective (xp M y)
  · by_cases h₁ : x₁ ∈ hwK M y
    · rw [flag_true h₁]
      exact (avg_le fun π ↦ avg_le fun k' ↦ avg_le fun k ↦ flag_le_one _).trans
        (le_add_right le_self_add)
    by_cases h₂ : x₂ ∈ hwK M y
    · rw [flag_true h₂]
      exact (avg_le fun π ↦ avg_le fun k' ↦ avg_le fun k ↦ flag_le_one _).trans
        (le_add_right le_add_self)
    exact (le_trans (avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦
      flag_mono fun h ↦ h.2) (avg_incX_pair M y hA hx h₁ h₂)).trans le_add_self
  · exact (avg_le fun π ↦ avg_le fun k' ↦ avg_le fun k ↦ by
      rw [flag_false fun h ↦ hA h.1]).trans zero_le

/-- **Two eligible rates are both incident** for at most `2 R / |X| + R² meetCost` of
`(y, π, k', k)`, at distinct entering rates. -/
theorem avg_pair_le {x₁ x₂ : X} (hx : x₁ ≠ x₂) (he₁ : ∀ y r, r.1.2.val = 0 → xp M y r ≠ x₁)
    (he₂ : ∀ y r, r.1.2.val = 0 → xp M y r ≠ x₂) :
    avg (fun y : Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        avg fun k : X → Z ↦
          flag (Function.Injective (xp M y) ∧ IncX M π k k' y x₁ ∧ IncX M π k k' y x₂)) ≤
      2 * ((Fintype.card Round : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
        (Fintype.card Round : ℝ≥0∞) ^ 2 * meetCost X Z := by
  refine (avg_mono fun y ↦ avg_pair_y M y hx).trans ?_
  rw [avg_add, avg_add, avg_const, two_mul]
  exact add_le_add (add_le_add (avg_mem_hwK_le M he₁) (avg_mem_hwK_le M he₂)) le_rfl

end params

end leanSphincs.QuantumGame.Qrpm.Load

end
