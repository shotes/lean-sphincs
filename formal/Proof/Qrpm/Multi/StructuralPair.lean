module

public import Proof.Qrpm.Multi.Forest
public import Proof.Qrpm.Multi.Incidence
public import Proof.Qrpm.Assembly.EligibleLoad
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# Digest labels incident to the structural hardwire of all users, at the actual roots

The structural rows of all `n` users read `h` at the union `gHwH` of their cells, `k` at the union
`gHwK` of their entering rates and `k'` at the union `gHwK'` of their middle rates, for one shared
`(π, k, k')` and independent round outputs `y i`. `HwLoad2J M rt`: at the vector `rt` of the
**actual roots**, for every digest owner `j` and request `m`, no three distinct bases of `m` have a
label of `j` incident to these global sets. The roots are an argument, not a universal quantifier:
the cut passes `rt j = rootBytes p (y j)`.

* **Semantic eligibility** (`xp_ne_hmIn_apart`): when the digest parameter of `j` is apart from
  the first address bytes of every multi-round position (`MixedTarget.ParamApart`), **no** base of
  `j` enters at a first structural block of **any** user, under any root. A one-block structural
  input has another padded length than the 120-byte digest input; a multi-block one would put the
  digest parameter at its address bytes `[20, 40)`. There is no exception per structural owner.
* `avg_mem_gHwK_le`: a rate read off `y`, blind to every non-last round output and never a first
  structural block, is a structural entering rate of some user for at most `R / |X|` of `y`,
  `R = n · #Round`: a later row adds its predecessor output, a coordinate read neither by the
  labels nor by the root (`rootBytes` reads only `lastR rootPos`). `avg_rateAt_mem_le`: at the
  root `ρ (y j)` of the owner.
* `avg_incXJ_pair`: at injective joint entering rates, the joint `k` table (`ktableJ`) reparametrizes
  every row of every user; two distinct eligible rates off the entering rates both meet some rows
  for at most `R² meetCost`. `avg_pairBadJ_le`: for each fixed `y`, two bases of one request at the
  actual root.
* `avg_not_hwLoad2J_le`: over `y`, `π`, `k'`, `k`, with all digest parameters apart and distinct
  public parameters, `HwLoad2J` at the roots `ρ (y j)` fails for at most
  `R² / |X| + n 2^480 R / |X| + n 2^640 R² meetCost` (injective joint entering rates,
  `avg_xpJ_not_injective`; one label at an entering rate, a union over owner, request and base;
  two labels off the entering rates, a union over owner, request and the ordered pair of bases).
  The exceptions are additive flags, not a conditioning denominator. No root multiplier.
* `avg_not_hwLoad2J_users_le`: over the public words as well, at the actual roots
  `rootBytes p (y j)`, at most `hwCost n R = E_hw` (`ShadowWorld.avg_not_apart` for the parameters).
  `hwCost_le`: at most `n 2^-67` for `n ≤ 2^40` users and `R ≤ n 2^64`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Model Spec Private QuantumBridge Keccak Paths
open leanSphincs.Security leanSphincs.Security.Graph

section params

variable [Params] {n : ℕ} (M : Fin n → Mat)

/-! ## The global structural cells -/

/-- The structural `h` cells of all users. -/
noncomputable def gHwH (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Fin n → Round → X) :
    Finset Z :=
  univ.biUnion fun i ↦ hwH (M i) π k k' (y i)

/-- The structural entering rates of all users. -/
noncomputable def gHwK (y : Fin n → Round → X) : Finset X :=
  univ.biUnion fun i ↦ hwK (M i) (y i)

/-- The structural middle rates of all users. -/
noncomputable def gHwK' (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Fin n → Round → X) :
    Finset X :=
  univ.biUnion fun i ↦ hwK' (M i) π k k' (y i)

/-- The digest public word of user `j`: the bytes of its public parameter. -/
def gWord (j : Fin n) : Bytes := bytesLE hashBytes (M j).P

theorem length_gWord (j : Fin n) : (gWord M j).length = N :=
  (bytesLE_length _ _).trans hashBytes_eq

/-- **The eligible load of the global structural hardwire at the roots `rt`**: no digest owner has
a request with three distinct bases incident to the structural rows of all users. -/
def HwLoad2J (rt : Fin n → Bytes) (π : Equiv.Perm (X × Z)) (k k' : X → Z)
    (y : Fin n → Round → X) : Prop :=
  ∀ j : Fin n, ∀ (m : Req) (b₁ b₂ b₃ : Stopped.Base), b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
    Hit (gWord M j) (rt j) k k' π (gHwH M π k k' y) (gHwK M y) (gHwK' M π k k' y) (m, b₁) →
    Hit (gWord M j) (rt j) k k' π (gHwH M π k k' y) (gHwK M y) (gHwK' M π k k' y) (m, b₂) →
    Hit (gWord M j) (rt j) k k' π (gHwH M π k k' y) (gHwK M y) (gHwK' M π k k' y) (m, b₃) → False

/-- **Two incident bases per request** for the global structural sets, for every owner at its
root. -/
theorem hload_of_hwLoad2J {rt : Fin n → Bytes} {π : Equiv.Perm (X × Z)} {k k' : X → Z}
    {y : Fin n → Round → X} (h : HwLoad2J M rt π k k' y) (j : Fin n) (m : Req) :
    ∃ S : Finset Stopped.Base, #S ≤ 2 ∧
      ∀ b, Hit (gWord M j) (rt j) k k' π (gHwH M π k k' y) (gHwK M y) (gHwK' M π k k' y) (m, b) →
        b ∈ S :=
  hload_of_three fun b₁ b₂ b₃ h₁₂ h₁₃ h₂₃ ↦ h j m b₁ b₂ b₃ h₁₂ h₁₃ h₂₃

/-! ## Semantic eligibility -/

/-- **An apart digest parameter never enters at a first structural block of any user.** -/
theorem xp_ne_hmIn_apart {parameter : PublicParameter} (hP : MixedTarget.ParamApart parameter)
    (M₀ : Mat) {root : Bytes} (hr : root.length = N) (m : Req) (b : Stopped.Base)
    (y : Round → X) (r : Round) (h0 : r.1.2.val = 0) :
    xp M₀ y r ≠ (hmIn (bytesLE hashBytes parameter) root (m, b)).1 := by
  intro e
  have hp : (bytesLE hashBytes parameter).length = N := (bytesLE_length _ _).trans hashBytes_eq
  have hh : (hmIn (bytesLE hashBytes parameter) root (m, b)).1 =
      blockOf (Quantum.Layout.firstBlock padFirst
        (Stopped.addr (bytesLE hashBytes parameter) root m b)) :=
    congrArg Prod.fst (firstState_eq padFirst _)
  rw [xp_first M₀ y r h0, hh] at e
  have fb := GraphTarget.blockOf_inj (Quantum.Layout.length_firstBlock _ _)
    (Quantum.Layout.length_firstBlock _ _) e
  have la := Stopped.length_addr hp hr m b
  set s := r.1.1
  have lc := length_cell M₀.P M₀.ots M₀.fts s (lab M₀ y)
  by_cases h1 : nBlk s = 1
  · have hs : 42 + 20 * slotCount s < 136 := by
      unfold nBlk at h1
      omega
    have e' := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) (by omega)
      (by omega) fb).1
    have := congrArg List.length e'
    omega
  · have t := Quantum.Layout.take_eq_of_firstBlock_eq (k := 40) (by norm_num) (by omega)
      (by omega) fb
    have key (l : List UInt8) : (l.drop 20).take 20 = (l.take 40).drop 20 := by
      rw [List.drop_take]
    have e2 := key (canonicalGraphInput M₀.P M₀.ots M₀.fts s (lab M₀ y))
    rw [t, ← key, addr_param hp] at e2
    have h1' : (canonicalGraphInput M₀.P M₀.ots M₀.fts s (lab M₀ y)).drop 20 =
        tweakBytes s.domain ++ (canonicalGraphSlots M₀.ots M₀.fts (lab M₀ y) s).flatMap
          (bytesLE hashBytes) := by
      simp only [canonicalGraphInput, tweakableHashInput, List.append_assoc]
      rw [List.drop_left' (length_bytesP _)]
    have hl : 20 ≤ (tweakBytes s.domain).length := by rw [tweakBytes, fieldBytes_length]; omega
    rw [h1', List.take_append_of_le_length hl] at e2
    exact hP s (by have := nBlk_pos s; omega) e2

/-! ## Incidence of a rate to the rows of all users -/

/-- **A rate incident to the structural rows of all users**: its `h` cell, the rate itself or its
middle rate. -/
def IncXJ (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Fin n → Round → X) (x : X) : Prop :=
  gcap k' (π (x, k x)) ∈ gHwH M π k k' y ∨ x ∈ gHwK M y ∨ (π (x, k x)).1 ∈ gHwK' M π k k' y

theorem incXJ_of_hit {P root : Bytes} (hp : P.length = N) (hr : root.length = N)
    {π : Equiv.Perm (X × Z)} {k k' : X → Z} {y : Fin n → Round → X} {d : Lab}
    (h : Hit P root k k' π (gHwH M π k k' y) (gHwK M y) (gHwK' M π k k' y) d) :
    IncXJ M π k k' y (hmIn P root d).1 :=
  (hit_iff hp hr).mp h

theorem xpJ_mem_gHwK (y : Fin n → Round → X) (u : Fin n × Round) : xpJ M y u ∈ gHwK M y :=
  mem_biUnion.mpr ⟨u.1, mem_univ _, mem_image.mpr ⟨u.2, mem_univ _, rfl⟩⟩

/-- Off the entering rates, an incident rate meets a row of some user at its reparametrized
entry. -/
theorem meet_of_incXJ {π : Equiv.Perm (X × Z)} {k k' : X → Z} {y : Fin n → Round → X} {x : X}
    (hx : x ∉ gHwK M y) (h : IncXJ M π k k' y x) :
    ∃ u : Fin n × Round, Meet π k' (x, k x) (xpJ M y u, (ktableJ M π k' y).tab k u) := by
  rcases h with h | h | h
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp h
    obtain ⟨r, -, e⟩ := mem_image.mp hi
    refine ⟨(i, r), Or.inr ?_⟩
    rw [ktableJ_tab]
    change _ = gcap k' (π (xp (M i) (y i) r, (ktable (M i) π k' (y i)).tab k r))
    rw [← cap_entr (M i) π k' (y i) k r]
    exact e.symm
  · exact absurd h hx
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp h
    obtain ⟨r, -, e⟩ := mem_image.mp hi
    refine ⟨(i, r), Or.inl ?_⟩
    rw [ktableJ_tab]
    change _ = (π (xp (M i) (y i) r, (ktable (M i) π k' (y i)).tab k r)).1
    rw [← mid_entr (M i) π k k' (y i) r]
    exact e.symm

/-- **Two distinct rates off the entering rates are both incident** to the rows of all users for
at most `R² meetCost` of `(π, k', k)`, at injective joint entering rates. -/
theorem avg_incXJ_pair (y : Fin n → Round → X) (hA : Function.Injective (xpJ M y)) {x₁ x₂ : X}
    (hx : x₁ ≠ x₂) (h₁ : x₁ ∉ gHwK M y) (h₂ : x₂ ∉ gHwK M y) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
        flag (IncXJ M π k k' y x₁ ∧ IncXJ M π k k' y x₂)) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * meetCost X Z := by
  let G : Equiv.Perm (X × Z) → (X → Z) → (Fin n × Round → Z) → Z → Z → ℝ≥0∞ :=
    fun π k' c u₁ u₂ ↦ flag (∃ uu : (Fin n × Round) × (Fin n × Round),
      Meet π k' (x₁, u₁) (xpJ M y uu.1, c uu.1) ∧ Meet π k' (x₂, u₂) (xpJ M y uu.2, c uu.2))
  have hne (x : X) (hx : x ∉ gHwK M y) (u : Fin n × Round) : xpJ M y u ≠ x := fun e ↦
    hx (e ▸ xpJ_mem_gHwK M y u)
  have h1 (π : Equiv.Perm (X × Z)) (k' k : X → Z) :
      flag (IncXJ M π k k' y x₁ ∧ IncXJ M π k k' y x₂) ≤
        G π k' ((ktableJ M π k' y).tab k) (k x₁) (k x₂) := flag_mono fun h ↦ by
    obtain ⟨u₁, e₁⟩ := meet_of_incXJ M h₁ h.1
    obtain ⟨u₂, e₂⟩ := meet_of_incXJ M h₂ h.2
    exact ⟨(u₁, u₂), e₁, e₂⟩
  have h2 (π : Equiv.Perm (X × Z)) (k' : X → Z) :
      avg (fun k : X → Z ↦ G π k' ((ktableJ M π k' y).tab k) (k x₁) (k x₂)) =
        avg fun c : Fin n × Round → Z ↦ avg fun k : X → Z ↦ G π k' c (k x₁) (k x₂) := by
    have hI : ∀ c, (ktableJ M π k' y).Inj c := ktableJ_inj M π k' y hA
    have e := (ktableJ M π k' y).avg_mask fun c H ↦ G π k' c (H x₁) (H x₂)
    simp only [flag_true (hI _), one_mul] at e
    rw [← e]
    refine avg_congr fun c ↦ avg_congr fun k ↦ ?_
    have f₁ : (ktableJ M π k' y).fillV c k x₁ = k x₁ :=
      MaskTable.fill_of_forall_ne fun u ↦ hne x₁ h₁ u
    have f₂ : (ktableJ M π k' y).fillV c k x₂ = k x₂ :=
      MaskTable.fill_of_forall_ne fun u ↦ hne x₂ h₂ u
    rw [f₁, f₂]
  have h3 (c : Fin n × Round → Z) (u₁ u₂ : Z) :
      avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ G π k' c u₁ u₂) ≤
        (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * meetCost X Z := by
    have hq : (x₁, u₁) ≠ (x₂, u₂) := fun e ↦ hx (congrArg Prod.fst e)
    have hp (x : X) (hx : x ∉ gHwK M y) (u : Z) (v : Fin n × Round) :
        (x, u) ≠ (xpJ M y v, c v) :=
      fun e ↦ hne x hx v (congrArg Prod.fst e).symm
    exact avg_meet_union (fun v : Fin n × Round ↦ (xpJ M y v, c v)) hq (hp x₁ h₁ u₁)
      (hp x₂ h₂ u₂) two_le_card_state
  calc _ ≤ avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
          G π k' ((ktableJ M π k' y).tab k) (k x₁) (k x₂)) :=
        avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦ h1 π k' k
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun c : Fin n × Round → Z ↦
          avg fun k : X → Z ↦ G π k' c (k x₁) (k x₂)) :=
        avg_congr fun π ↦ avg_congr fun k' ↦ h2 π k'
    _ = avg (fun c : Fin n × Round → Z ↦ avg fun k : X → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun k' : X → Z ↦ G π k' c (k x₁) (k x₂)) := by
        calc _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun c : Fin n × Round → Z ↦
                avg fun k' : X → Z ↦ avg fun k : X → Z ↦ G π k' c (k x₁) (k x₂)) :=
              avg_congr fun π ↦ avg_comm _
          _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun c : Fin n × Round → Z ↦
                avg fun k : X → Z ↦ avg fun k' : X → Z ↦ G π k' c (k x₁) (k x₂)) :=
              avg_congr fun π ↦ avg_congr fun c ↦ avg_comm _
          _ = avg (fun c : Fin n × Round → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
                avg fun k : X → Z ↦ avg fun k' : X → Z ↦ G π k' c (k x₁) (k x₂)) := avg_comm _
          _ = _ := avg_congr fun c ↦ avg_comm _
    _ ≤ _ := avg_le fun c ↦ avg_le fun k ↦ h3 c (k x₁) (k x₂)

/-! ## One label at a structural entering rate -/

/-- **A rate read off `y`, blind to the non-last round outputs and never a first structural block,
is a structural entering rate of some user** for at most `R / |X|` of `y`. A later row is its
predecessor output plus a block: one coordinate against a function of the others. -/
theorem avg_mem_gHwK_le (x : (Fin n → Round → X) → X)
    (hx : ∀ y i (r : Round), r.1.2.val = 0 → xp (M i) (y i) r ≠ x y)
    (hu : ∀ y i (a : Round), (∀ c, a ≠ lastR c) → ∀ x' : X,
      x (Function.update y i (Function.update (y i) a x')) = x y) :
    avg (fun y : Fin n → Round → X ↦ flag (x y ∈ gHwK M y)) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hp : ∀ u : Fin n × Round, avg (fun y : Fin n → Round → X ↦ flag (xpJ M y u = x y)) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
    rintro ⟨i, r⟩
    by_cases hr : r.1.2.val = 0
    · exact (avg_le fun y ↦ le_of_eq (flag_false (hx y i r hr))).trans zero_le
    · have ha := prevR_ne_lastR r hr
      have := avg_flag_coord2_eq i (prevR r hr)
        (fun y ↦ x y - (bl (M i) (y i) r.1.1).getD r.1.2.val 0) fun y x' ↦ by
          have hb := bl_updateJ M ha y i i x' r.1.1
          rw [update_self'] at hb
          simp only [hu y i (prevR r hr) ha x', update_self', hb]
      refine le_of_eq (Eq.trans (avg_congr fun y ↦ congrArg flag (propext ?_)) this)
      simp only [xpJ]
      rw [xp_prev (M i) r hr, eq_sub_iff_add_eq]
  have h := avg_flag_list (Θ := Fin n → Round → X) (univ : Finset (Fin n × Round)).toList
    (fun u y ↦ xpJ M y u = x y) hp
  rw [Finset.length_toList, Finset.card_univ] at h
  refine le_trans (avg_mono fun y ↦ flag_mono fun hm ↦ ?_) h
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hm
  obtain ⟨r, -, hr⟩ := mem_image.mp hi
  exact ⟨(i, r), Finset.mem_toList.mpr (mem_univ _), hr⟩

/-- The entering rate of base `b` of request `m` of owner `j`, at the root `ρ (y j)`. -/
def rateAt (ρ : (Round → X) → Bytes) (j : Fin n) (m : Req) (b : Stopped.Base)
    (y : Fin n → Round → X) : X :=
  (hmIn (gWord M j) (ρ (y j)) (m, b)).1

/-- **A label at the actual root of its owner is a structural entering rate** for at most
`R / |X|` of `y`, the root blind to the non-last round outputs. -/
theorem avg_rateAt_mem_le {ρ : (Round → X) → Bytes} (hρl : ∀ y₀, (ρ y₀).length = N)
    (hρ : ∀ y₀ (a : Round), (∀ c, a ≠ lastR c) → ∀ x : X, ρ (Function.update y₀ a x) = ρ y₀)
    {j : Fin n} (hP : MixedTarget.ParamApart (M j).P) (m : Req) (b : Stopped.Base) :
    avg (fun y : Fin n → Round → X ↦ flag (rateAt M ρ j m b y ∈ gHwK M y)) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ :=
  avg_mem_gHwK_le M (rateAt M ρ j m b)
    (fun y i r h0 ↦ xp_ne_hmIn_apart hP (M i) (hρl (y j)) m b (y i) r h0)
    fun y i a ha x ↦ by
      unfold rateAt
      by_cases hj : j = i
      · subst hj
        rw [update_self', hρ _ a ha]
      · rw [update_ne hj]

/-! ## Two labels off the structural entering rates -/

/-- Two distinct bases of request `m` of owner `j` at its root `rt j`, both incident off the
structural entering rates, at injective joint entering rates. -/
def PairBadJ (rt : Fin n → Bytes) (j : Fin n) (m : Req) (b₁ b₂ : Stopped.Base)
    (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Fin n → Round → X) : Prop :=
  b₁ ≠ b₂ ∧ Function.Injective (xpJ M y) ∧
    (hmIn (gWord M j) (rt j) (m, b₁)).1 ∉ gHwK M y ∧
    (hmIn (gWord M j) (rt j) (m, b₂)).1 ∉ gHwK M y ∧
    IncXJ M π k k' y (hmIn (gWord M j) (rt j) (m, b₁)).1 ∧
    IncXJ M π k k' y (hmIn (gWord M j) (rt j) (m, b₂)).1

/-- **Three incident bases** give one base at a structural entering rate or a bad pair: no
exception per structural owner. -/
theorem not_hwLoad2J_imp {rt : Fin n → Bytes} (hrt : ∀ j, (rt j).length = N)
    {π : Equiv.Perm (X × Z)} {k k' : X → Z} {y : Fin n → Round → X}
    (hA : Function.Injective (xpJ M y)) (h : ¬HwLoad2J M rt π k k' y) :
    (∃ j m b, (hmIn (gWord M j) (rt j) (m, b)).1 ∈ gHwK M y) ∨
      ∃ j m b₁ b₂, PairBadJ M rt j m b₁ b₂ π k k' y := by
  unfold HwLoad2J at h
  push Not at h
  obtain ⟨j, m, b₁, b₂, b₃, h₁₂, -, -, i₁, i₂, -⟩ := h
  by_cases e₁ : (hmIn (gWord M j) (rt j) (m, b₁)).1 ∈ gHwK M y
  · exact Or.inl ⟨j, m, b₁, e₁⟩
  by_cases e₂ : (hmIn (gWord M j) (rt j) (m, b₂)).1 ∈ gHwK M y
  · exact Or.inl ⟨j, m, b₂, e₂⟩
  exact Or.inr ⟨j, m, b₁, b₂, h₁₂, hA, e₁, e₂, incXJ_of_hit M (length_gWord M j) (hrt j) i₁,
    incXJ_of_hit M (length_gWord M j) (hrt j) i₂⟩

/-- **For one `y`**, a bad pair at the roots `rt` for at most `R² meetCost` of `(π, k', k)`. -/
theorem avg_pairBadJ_le {rt : Fin n → Bytes} (hrt : ∀ j, (rt j).length = N) (j : Fin n)
    (m : Req) (b₁ b₂ : Stopped.Base) (y : Fin n → Round → X) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
        flag (PairBadJ M rt j m b₁ b₂ π k k' y)) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * meetCost X Z := by
  by_cases hb : b₁ ≠ b₂ ∧ Function.Injective (xpJ M y) ∧
      (hmIn (gWord M j) (rt j) (m, b₁)).1 ∉ gHwK M y ∧
      (hmIn (gWord M j) (rt j) (m, b₂)).1 ∉ gHwK M y
  · obtain ⟨hne, hA, h₁, h₂⟩ := hb
    have hx : (hmIn (gWord M j) (rt j) (m, b₁)).1 ≠ (hmIn (gWord M j) (rt j) (m, b₂)).1 :=
      fun e ↦ hne (congrArg Prod.snd (hmIn_fst_injective (length_gWord M j) (hrt j) e))
    exact le_trans (avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦
      flag_mono fun h ↦ h.2.2.2.2) (avg_incXJ_pair M y hA hx h₁ h₂)
  · exact (avg_le fun π ↦ avg_le fun k' ↦ avg_le fun k ↦ le_of_eq (flag_false fun h ↦
      hb ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)).trans zero_le

/-! ## The union -/

/-- **The global eligible load at the roots `ρ (y j)` fails** for at most
`R² / |X| + n 2^480 R / |X| + n 2^640 R² meetCost` of `(y, π, k', k)`, when every digest
parameter is apart and the public parameters are distinct. -/
theorem avg_not_hwLoad2J_le (ρ : (Round → X) → Bytes) (hρl : ∀ y₀, (ρ y₀).length = N)
    (hρ : ∀ y₀ (a : Round), (∀ c, a ≠ lastR c) → ∀ x : X, ρ (Function.update y₀ a x) = ρ y₀)
    (hP : Function.Injective fun i ↦ (M i).P) (hap : ∀ j, MixedTarget.ParamApart (M j).P) :
    avg (fun y : Fin n → Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        avg fun k : X → Z ↦ flag (¬HwLoad2J M (fun j ↦ ρ (y j)) π k k' y)) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        n * 2 ^ 480 * ((Fintype.card (Fin n × Round) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
        n * 2 ^ 640 * ((Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * meetCost X Z) := by
  have hpt (y : Fin n → Round → X) (π : Equiv.Perm (X × Z)) (k' k : X → Z) :
      flag (¬HwLoad2J M (fun j ↦ ρ (y j)) π k k' y) ≤ flag (¬Function.Injective (xpJ M y)) +
        ∑ j : Fin n, ∑ m : Req, ∑ b : Stopped.Base, flag (rateAt M ρ j m b y ∈ gHwK M y) +
        ∑ j : Fin n, ∑ m : Req, ∑ b₁ : Stopped.Base, ∑ b₂ : Stopped.Base,
          flag (PairBadJ M (fun j ↦ ρ (y j)) j m b₁ b₂ π k k' y) := by
    refine (flag_mono fun h ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add
      ((flag_or_le _ _).trans (add_le_add le_rfl ((flag_exists_le_sum _).trans
        (sum_le_sum fun _ _ ↦ (flag_exists_le_sum _).trans
          (sum_le_sum fun _ _ ↦ flag_exists_le_sum _))))) (flag_exists4_le _)))
    by_cases hA : Function.Injective (xpJ M y)
    · rcases not_hwLoad2J_imp M (fun j ↦ hρl (y j)) hA h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    · exact Or.inl (Or.inl hA)
  calc _ ≤ avg (fun y : Fin n → Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun k' : X → Z ↦ avg fun k : X → Z ↦ flag (¬Function.Injective (xpJ M y)) +
          ∑ j : Fin n, ∑ m : Req, ∑ b : Stopped.Base, flag (rateAt M ρ j m b y ∈ gHwK M y) +
          ∑ j : Fin n, ∑ m : Req, ∑ b₁ : Stopped.Base, ∑ b₂ : Stopped.Base,
            flag (PairBadJ M (fun j ↦ ρ (y j)) j m b₁ b₂ π k k' y)) :=
        avg_mono fun y ↦ avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦ hpt y π k' k
    _ = avg (fun y : Fin n → Round → X ↦ flag (¬Function.Injective (xpJ M y))) +
        ∑ j : Fin n, ∑ m : Req, ∑ b : Stopped.Base,
          avg (fun y : Fin n → Round → X ↦ flag (rateAt M ρ j m b y ∈ gHwK M y)) +
        ∑ j : Fin n, ∑ m : Req, ∑ b₁ : Stopped.Base, ∑ b₂ : Stopped.Base,
          avg (fun y : Fin n → Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
            avg fun k' : X → Z ↦ avg fun k : X → Z ↦
              flag (PairBadJ M (fun j ↦ ρ (y j)) j m b₁ b₂ π k k' y)) := by
        simp only [avg_add, avg_const, avg_finset_sum]
    _ ≤ (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ∑ _j : Fin n, ∑ _m : Req, ∑ _b : Stopped.Base,
          (Fintype.card (Fin n × Round) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ∑ _j : Fin n, ∑ _m : Req, ∑ _b₁ : Stopped.Base, ∑ _b₂ : Stopped.Base,
          (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * meetCost X Z :=
        add_le_add (add_le_add (avg_xpJ_not_injective M hP) (sum_le_sum fun j _ ↦
          sum_le_sum fun m _ ↦ sum_le_sum fun b _ ↦ avg_rateAt_mem_le M hρl hρ (hap j) m b))
          (sum_le_sum fun j _ ↦ sum_le_sum fun m _ ↦ sum_le_sum fun b₁ _ ↦
            sum_le_sum fun b₂ _ ↦ avg_le fun y ↦
              avg_pairBadJ_le M (fun j ↦ hρl (y j)) j m b₁ b₂ y)
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
        rw [card_base, card_req, show (2 : ℝ≥0∞) ^ 480 = 2 ^ 320 * 2 ^ 160 by rw [← pow_add],
          show (2 : ℝ≥0∞) ^ 640 = 2 ^ 320 * 2 ^ 160 * 2 ^ 160 by rw [← pow_add, ← pow_add]]
        generalize (2 : ℝ≥0∞) ^ 320 = a
        generalize (2 : ℝ≥0∞) ^ 160 = b
        ring

end params

/-! ## Over the users' public words, at the actual roots -/

/-- **The structural pair cost** `E_hw = n 2^-68 + R² / |X| + n 2^480 R / |X| +
n 2^640 R² meetCost`. -/
noncomputable def hwCost (n R : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (R : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
    n * 2 ^ 480 * ((R : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
    n * 2 ^ 640 * ((R : ℝ≥0∞) ^ 2 * meetCost X Z)

/-- **Every digest parameter is apart** but for `n 2^-68` of the users' public words. -/
theorem avg_not_apart_users (p : Profile) {n : ℕ} (T : Fin n → Table) :
    avg (fun A : Fin n → Word ↦
      flag (¬∀ j, letI := p.params; MixedTarget.ParamApart (mats p A T j).P)) ≤
      n * ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
  let _ := p.params
  refine (avg_mono fun A ↦ (flag_mono fun h ↦ not_forall.mp h).trans (flag_exists_le_sum
    fun j : Fin n ↦ ¬MixedTarget.ParamApart (mats p A T j).P)).trans ?_
  rw [avg_finset_sum]
  calc ∑ j : Fin n, avg (fun A : Fin n → Word ↦ flag (¬MixedTarget.ParamApart (mats p A T j).P))
      ≤ ∑ _j : Fin n, ((2 : ℝ≥0∞) ^ 68)⁻¹ := sum_le_sum fun j _ ↦
        (avg_coord j fun w : Word ↦
          flag (¬MixedTarget.ParamApart (Core.material p w (T j)).P)).trans_le
          (GraphRuntime.Staged.Pruning.avg_not_apart p (T j))
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The actual root reads only the last round of the top root, so it is blind to every non-last
round output. -/
theorem rootBytes_update (p : Profile) (y₀ : @Round p.params → X) (a : @Round p.params)
    (ha : ∀ c, a ≠ @lastR p.params c) (x : X) :
    GraphLabels.rootBytes p (Function.update y₀ a x) = GraphLabels.rootBytes p y₀ := by
  simp only [GraphLabels.rootBytes]
  rw [Function.update_of_ne (ha _).symm]

theorem rootBytes_length (p : Profile) (y₀ : @Round p.params → X) :
    (GraphLabels.rootBytes p y₀).length = N := by
  let _ := p.params
  exact (bytesLE_length _ _).trans hashBytes_eq

/-- **The global eligible load at the actual roots**: with injective words, `HwLoad2J` at the roots
`rootBytes p (y j)` fails for at most `hwCost n R` of `(A, y, π, k', k)`, `R = n · #Round`. -/
theorem avg_not_hwLoad2J_users_le (p : Profile) {n : ℕ} (T : Fin n → Table) :
    avg (fun A : Fin n → Word ↦ avg fun y : Fin n → @Round p.params → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
        flag (Function.Injective A ∧ ¬letI := p.params;
          HwLoad2J (mats p A T) (fun j ↦ GraphLabels.rootBytes p (y j)) π k k' y)) ≤
      hwCost n (Fintype.card (Fin n × @Round p.params)) := by
  let _ := p.params
  have hpt (A : Fin n → Word) : avg (fun y : Fin n → Round → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg fun k : X → Z ↦
        flag (Function.Injective A ∧
          ¬HwLoad2J (mats p A T) (fun j ↦ GraphLabels.rootBytes p (y j)) π k k' y)) ≤
      flag (¬∀ j, MixedTarget.ParamApart (mats p A T j).P) +
        ((Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
          n * 2 ^ 480 * ((Fintype.card (Fin n × Round) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
          n * 2 ^ 640 * ((Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * meetCost X Z)) := by
    by_cases hA : Function.Injective A
    · by_cases hap : ∀ j, MixedTarget.ParamApart (mats p A T j).P
      · rw [flag_false (not_not_intro hap), zero_add]
        exact (avg_mono fun y ↦ avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦
          flag_mono fun h ↦ h.2).trans (avg_not_hwLoad2J_le (mats p A T)
            (GraphLabels.rootBytes p) (rootBytes_length p) (rootBytes_update p)
            (mats_P_inj p T hA) hap)
      · rw [flag_true hap]
        exact (avg_le fun y ↦ avg_le fun π ↦ avg_le fun k' ↦ avg_le fun k ↦
          Load.flag_le_one _).trans le_self_add
    · exact (avg_le fun y ↦ avg_le fun π ↦ avg_le fun k' ↦ avg_le fun k ↦ by
        rw [flag_false fun h ↦ hA h.1]).trans zero_le
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_const]
  exact (add_le_add (avg_not_apart_users p T) le_rfl).trans_eq (by rw [hwCost]; ac_rfl)

/-- **At most `n 2^-67`** for `n ≤ 2^40` users and `R ≤ n 2^64` rows. -/
theorem hwCost_le {n R : ℕ} (hn : n ≤ 2 ^ 40) (hR : R ≤ n * 2 ^ 64) :
    hwCost n R ≤ n * ((2 : ℝ≥0∞) ^ 67)⁻¹ := by
  have hnu : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  have hR1 : (R : ℝ≥0∞) ≤ (n : ℝ≥0∞) * 2 ^ 64 := by exact_mod_cast hR
  have hR2 : (R : ℝ≥0∞) ≤ 2 ^ 104 :=
    hR1.trans ((mul_le_mul' hnu le_rfl).trans_eq (by rw [← pow_add]))
  have hRR : (R : ℝ≥0∞) ^ 2 ≤ (n : ℝ≥0∞) * 2 ^ 168 :=
    calc (R : ℝ≥0∞) ^ 2 ≤ ((n : ℝ≥0∞) * 2 ^ 64) * 2 ^ 104 := by
          rw [sq]; exact mul_le_mul' hR1 hR2
      _ = (n : ℝ≥0∞) * 2 ^ 168 := by rw [mul_assoc, ← pow_add]
  have hR22 : (R : ℝ≥0∞) ^ 2 ≤ 2 ^ 208 :=
    (pow_le_pow_left' hR2 2).trans_eq (by rw [← pow_mul])
  have t1 : (R : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ :=
    calc _ ≤ (n : ℝ≥0∞) * 2 ^ 168 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ := mul_le_mul' hRR le_rfl
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (pow_mul_inv_le (by norm_num))
  have t2 : 2 ^ 480 * ((R : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1088)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ :=
    calc _ ≤ (2 : ℝ≥0∞) ^ 480 * ((2 : ℝ≥0∞) ^ 104 * ((2 : ℝ≥0∞) ^ 1088)⁻¹) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc, ← pow_add]
          exact pow_mul_inv_le (by norm_num)
  have t3 : 2 ^ 640 * ((R : ℝ≥0∞) ^ 2 * meetCost X Z) ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ :=
    calc _ ≤ (2 : ℝ≥0∞) ^ 640 * ((2 : ℝ≥0∞) ^ 208 * ((2 : ℝ≥0∞) ^ 1023)⁻¹) := by
          gcongr
          exact meetCost_le
      _ ≤ _ := by rw [← mul_assoc, ← pow_add]; exact pow_mul_inv_le (by norm_num)
  have e70 : ((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹ + (((2 : ℝ≥0∞) ^ 70)⁻¹ +
      ((2 : ℝ≥0∞) ^ 70)⁻¹) = ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
    have h69 : ((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹ = ((2 : ℝ≥0∞) ^ 69)⁻¹ := by
      rw [← two_mul, two_mul_inv_pow]
    rw [h69, ← two_mul, two_mul_inv_pow]
  unfold hwCost
  rw [card_rate_inv]
  calc (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (R : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        (n : ℝ≥0∞) * 2 ^ 480 * ((R : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1088)⁻¹) +
        (n : ℝ≥0∞) * 2 ^ 640 * ((R : ℝ≥0∞) ^ 2 * meetCost X Z)
      = (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (R : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        (n : ℝ≥0∞) * (2 ^ 480 * ((R : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1088)⁻¹) +
          2 ^ 640 * ((R : ℝ≥0∞) ^ 2 * meetCost X Z)) := by
        rw [mul_assoc, mul_assoc, mul_add, add_assoc]
    _ ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ +
        (n : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹) := by gcongr
    _ = (n : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 68)⁻¹ + (((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹ +
        ((2 : ℝ≥0∞) ^ 70)⁻¹)) := by ring
    _ ≤ (n : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 68)⁻¹ + (((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹ +
        (((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹))) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add le_rfl le_add_self))
    _ = _ := by rw [e70, ← two_mul, two_mul_inv_pow]

end leanSphincs.QuantumGame.Multi.Qrpm

end
