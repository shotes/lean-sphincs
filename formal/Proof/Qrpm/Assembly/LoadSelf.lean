module

public import Proof.Qrpm.Assembly.LoadRoot

@[expose] public section

/-!
# Aliases inside one message's randomizer window

For a request `m`, a base `b` is **self-aliased** (`selfBad`) when another base `b'` of the same
request reads `h` at the same cell. Under `CapLoad18`, more than thirty-six self-aliased bases give
three colliding pairs at three different cells (`exists_pairs_of_card_bad`: two fibers of at most
eighteen are removed greedily), hence six distinct labels with three independent capacity
equalities (`Pairs3`, `pairs3_of_not_selfLoad36`).

At distinct rates the cells are translates of `k'` at distinct points, so the three equalities
hold for `|Z|^-3` of `k'` (`avg_flag_targets`). The union over requests (`2^320`) and pair tuples
(`2^960`) gives `2^(320 + 960 - 1536) = 2^-256` (`avg_pairs3_le`, `avg_selfBad_le`). This union may
also range over the `2^160` roots, with the root an arbitrary function of all coordinates:
`2^-96` (`avg_not_selfLoad36_rootOf_le`). `HStatic18` may not
(`LoadKeccak`): at a fixed root, `HStatic18 ∧ SelfLoad36` fails for at most
`2^-128 + 2^-96 + 2^-256` (`avg_not_hStatic18_selfLoad36_le`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

open Model Spec Private QuantumBridge Keccak

/-! ## Generic counting -/

section generic

theorem flag_exists_le_sum {ι : Type} [Fintype ι] (P : ι → Prop) :
    flag (∃ i, P i) ≤ ∑ i, flag (P i) := by
  by_cases h : ∃ i, P i
  · obtain ⟨i, hi⟩ := h
    rw [flag_true ⟨i, hi⟩, ← flag_true hi]
    exact single_le_sum (f := fun i ↦ flag (P i)) (fun _ _ ↦ zero_le) (mem_univ i)
  · rw [flag_false h]
    exact zero_le

/-- A section of a fiber is at most the fiber. -/
theorem card_filter_section_le {A B Z : Type} [Fintype A] [Fintype B] [DecidableEq Z]
    (c : A × B → Z) (a : A) (z : Z) :
    #(univ.filter fun b ↦ c (a, b) = z) ≤ #(univ.filter fun p ↦ c p = z) :=
  card_le_card_of_injOn (fun b ↦ (a, b))
    (fun b hb ↦ by simpa using hb) fun _ _ _ _ h ↦ (Prod.mk.inj h).2

variable {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

/-- **Values at distinct points equal to translates of values at other points**: `|Z|^-|J|` of the
iid uniform values. -/
theorem avg_flag_targets [Nonempty Z] {J : Type} [Fintype J] [DecidableEq J] (r : J ↪ L)
    (a : J → L) (ha : ∀ j j', a j ≠ r j') (d : J → Z) :
    avg (fun u : L → Z ↦ flag (∀ j, u (r j) = u (a j) + d j)) =
      ((Fintype.card Z : ℝ≥0∞) ^ Fintype.card J)⁻¹ := by
  classical
  let C := {x : L // x ∉ Set.range r}
  let e : J ⊕ C ≃ L := (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl C)).trans
    (Equiv.sumCompl (· ∈ Set.range r))
  let t := (e.symm.arrowCongr (Equiv.refl Z)).trans (Equiv.sumArrowEquivProdArrow J C Z)
  have hC (j : J) : a j ∉ Set.range r := by
    rintro ⟨j', h⟩
    exact ha j j' h.symm
  let g : (J → Z) × (C → Z) → ℝ≥0∞ := fun x ↦ flag (∀ j, x.1 j = x.2 ⟨a j, hC j⟩ + d j)
  have h1 : ∀ u : L → Z, flag (∀ j, u (r j) = u (a j) + d j) = g (t u) := fun u ↦ rfl
  rw [avg_congr h1, avg_equiv t g, avg_prod, avg_comm]
  refine (avg_congr fun w ↦ ?_).trans (avg_const _)
  rw [avg_congr fun v ↦ congrArg flag
      (propext (funext_iff (f := v) (g := fun j ↦ w ⟨a j, hC j⟩ + d j)).symm),
    avg_flag_point, Fintype.card_fun, Nat.cast_pow]

end generic

/-! ## Three pairs at three cells -/

section pairs

variable {B Z : Type} [Fintype B] [DecidableEq B] [DecidableEq Z]

/-- Three pairs: distinct second members, and no first member is a second member. -/
def PairsDisj (x : Fin 3 → B × B) : Prop :=
  Function.Injective (fun j ↦ (x j).2) ∧ ∀ j j', (x j).1 ≠ (x j').2

/-- The self-aliased points of `c`: another point at the same value. -/
def selfAliased (c : B → Z) : Finset B :=
  univ.filter fun b ↦ ∃ b', b' ≠ b ∧ c b' = c b

/-- **Three colliding pairs at three cells**: fibers of at most eighteen and more than thirty-six
self-aliased points. -/
theorem exists_pairs_of_card_bad (c : B → Z) (hF : ∀ z, #(univ.filter fun b ↦ c b = z) ≤ 18)
    (h : 36 < #(selfAliased c)) :
    ∃ x : Fin 3 → B × B, PairsDisj x ∧ ∀ j, c (x j).2 = c (x j).1 := by
  set S := selfAliased c
  have hrem (T : Finset B) (b : B) : #T ≤ #(T.filter fun b' ↦ ¬c b' = c b) + 18 := by
    rw [← card_filter_add_card_filter_not (fun b' ↦ c b' = c b), add_comm]
    exact Nat.add_le_add_left ((card_le_card (filter_subset_filter _ (subset_univ T))).trans
      (hF (c b))) _
  obtain ⟨b₁, h₁⟩ := card_pos.mp (by omega : 0 < #S)
  have hS₁ : 0 < #(S.filter fun b' ↦ ¬c b' = c b₁) := by
    have := hrem S b₁
    omega
  obtain ⟨b₂, h₂⟩ := card_pos.mp hS₁
  have hS₂ : 0 < #((S.filter fun b' ↦ ¬c b' = c b₁).filter fun b' ↦ ¬c b' = c b₂) := by
    have := hrem S b₁
    have := hrem (S.filter fun b' ↦ ¬c b' = c b₁) b₂
    omega
  obtain ⟨b₃, h₃⟩ := card_pos.mp hS₂
  have m₂ := mem_filter.mp h₂
  have m₃ := mem_filter.mp h₃
  have m₃' := mem_filter.mp m₃.1
  have hb (b : B) (hb : b ∈ S) : ∃ b', b' ≠ b ∧ c b' = c b := (mem_filter.mp hb).2
  obtain ⟨p₁, n₁, e₁⟩ := hb b₁ h₁
  obtain ⟨p₂, n₂, e₂⟩ := hb b₂ m₂.1
  obtain ⟨p₃, n₃, e₃⟩ := hb b₃ m₃'.1
  have c₁₂ : c b₂ ≠ c b₁ := m₂.2
  have c₁₃ : c b₃ ≠ c b₁ := m₃'.2
  have c₂₃ : c b₃ ≠ c b₂ := m₃.2
  let x : Fin 3 → B × B := ![(b₁, p₁), (b₂, p₂), (b₃, p₃)]
  have hx : ∀ j, c (x j).2 = c (x j).1 := by
    intro j
    fin_cases j
    exacts [e₁, e₂, e₃]
  have hκ : ∀ i j, c (x i).1 = c (x j).1 → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij c₁₂.symm
      | exact absurd hij c₁₃.symm
      | exact absurd hij c₂₃.symm
      | exact absurd hij c₁₂
      | exact absurd hij c₁₃
      | exact absurd hij c₂₃
  have hn : ∀ j, (x j).2 ≠ (x j).1 := by
    intro j
    fin_cases j
    exacts [n₁, n₂, n₃]
  refine ⟨x, ⟨fun i j hij ↦ hκ i j ?_, fun j j' hjj' ↦ ?_⟩, hx⟩
  · have := congrArg c hij
    simp only at this
    rw [← hx i, ← hx j, this]
  · have hc : c (x j).1 = c (x j').1 := by rw [hjj', hx j']
    obtain rfl := hκ j j' hc
    exact hn j hjj'.symm

end pairs

/-! ## The self-aliases of `H_msg` -/

variable (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))

/-- The cells of the bases of request `m`. -/
def selfCell (m : Req) (b : Stopped.Base) : Z :=
  capCell k k' π (hmIn P root (m, b))

/-- **The self-aliased bases of request `m`**: another base of `m` reads `h` at the same cell. -/
def selfBad (m : Req) : Finset Stopped.Base :=
  selfAliased (selfCell P root k k' π m)

/-- **At most thirty-six self-aliased bases per request.** -/
def SelfLoad36 : Prop :=
  ∀ m : Req, #(selfBad P root k k' π m) ≤ 36

/-- Three colliding disjoint pairs of bases of one request. -/
def Pairs3 : Prop :=
  ∃ m : Req, ∃ x : Fin 3 → Stopped.Base × Stopped.Base, PairsDisj x ∧
    ∀ j, selfCell P root k k' π m (x j).2 = selfCell P root k k' π m (x j).1

variable {P root k k' π}

/-- **Over `CapLoad18`, more than thirty-six self-aliased bases give three colliding pairs.** -/
theorem pairs3_of_not_selfLoad36 (hL : HCapLoad18 P root k k' π)
    (h : ¬SelfLoad36 P root k k' π) : Pairs3 P root k k' π := by
  unfold SelfLoad36 at h
  push Not at h
  obtain ⟨m, hm⟩ := h
  obtain ⟨x, hx, he⟩ := exists_pairs_of_card_bad (selfCell P root k k' π m)
    (fun z ↦ (card_filter_section_le (fun a : Lab ↦ capCell k k' π (hmIn P root a)) m z).trans
      (hL z)) hm
  exact ⟨m, x, hx, he⟩

/-- The capacity bound per tuple: `|Z|^-3` of `k'` at distinct rates. -/
theorem avg_pairs_le {P root : Bytes} {k : X → Z} {π : Equiv.Perm (X × Z)}
    (hR : HRateInj P root k π) (m : Req) (x : Fin 3 → Stopped.Base × Stopped.Base) :
    avg (fun k' : X → Z ↦ flag (PairsDisj x ∧
      ∀ j, selfCell P root k k' π m (x j).2 = selfCell P root k k' π m (x j).1)) ≤
      ((2 : ℝ≥0∞) ^ 1536)⁻¹ := by
  by_cases hx : PairsDisj x
  · let base : Lab → Z := fun a ↦ (π ((hmIn P root a).1, (hmIn P root a).2 + k (hmIn P root a).1)).2
    let r : Fin 3 ↪ Lab := ⟨fun j ↦ (m, (x j).2), fun i j h ↦ hx.1 (Prod.mk.inj h).2⟩
    have h1 := avg_restrict ⟨fun a ↦ rateOut k π (hmIn P root a), hR⟩ (fun v : Lab → Z ↦
      flag (∀ j, v (r j) = v (m, (x j).1) + (base (m, (x j).1) - base (r j))))
    have h2 := avg_flag_targets r (fun j ↦ (m, (x j).1))
      (fun j j' e ↦ hx.2 j j' (Prod.mk.inj e).2) (fun j ↦ base (m, (x j).1) - base (r j))
    rw [Fintype.card_fin, card_capacity, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at h2
    refine le_trans (avg_mono fun k' ↦ flag_mono fun h j ↦ ?_) (h1.trans h2).le
    have e := h.2 j
    change base (r j) + k' (rateOut k π (hmIn P root (r j))) =
      base (m, (x j).1) + k' (rateOut k π (hmIn P root (m, (x j).1))) at e
    change k' (rateOut k π (hmIn P root (r j))) =
      k' (rateOut k π (hmIn P root (m, (x j).1))) + (base (m, (x j).1) - base (r j))
    generalize k' (rateOut k π (hmIn P root (r j))) = u₁ at e ⊢
    generalize k' (rateOut k π (hmIn P root (m, (x j).1))) = u₂ at e ⊢
    generalize base (r j) = c₁ at e ⊢
    generalize base (m, (x j).1) = c₂ at e ⊢
    have hu : u₁ = (c₁ + u₁) - c₁ := (add_sub_cancel_left c₁ u₁).symm
    rw [hu, e]
    abel
  · exact avg_le fun k' ↦ by rw [flag_false fun h ↦ hx h.1]; exact zero_le

theorem card_tuples_gen {B : Type} [Fintype B] [DecidableEq B] :
    (Fintype.card (Fin 3 → B × B) : ℝ≥0∞) = ((Fintype.card B : ℝ≥0∞) * Fintype.card B) ^ 3 := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul]

/-- `|Fin 3 → Base × Base| = 2^960`. -/
theorem card_tuples : (Fintype.card (Fin 3 → Stopped.Base × Stopped.Base) : ℝ≥0∞) = 2 ^ 960 := by
  rw [card_tuples_gen, card_base, ← pow_add, ← pow_mul]

/-- **Three colliding pairs in one request** at distinct rates: at most `2^-256` of `k'`, for every
public pair (`2^320` requests, `2^960` tuples, `2^-1536` each). -/
theorem avg_pairs3_le {P root : Bytes} {k : X → Z} {π : Equiv.Perm (X × Z)}
    (hR : HRateInj P root k π) :
    avg (fun k' : X → Z ↦ flag (Pairs3 P root k k' π)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  calc avg (fun k' : X → Z ↦ flag (Pairs3 P root k k' π))
      ≤ avg (fun k' : X → Z ↦ ∑ m : Req, ∑ x : Fin 3 → Stopped.Base × Stopped.Base,
          flag (PairsDisj x ∧
            ∀ j, selfCell P root k k' π m (x j).2 = selfCell P root k k' π m (x j).1)) :=
        avg_mono fun k' ↦ (flag_exists_le_sum _).trans (sum_le_sum fun m _ ↦ flag_exists_le_sum _)
    _ = ∑ m : Req, ∑ x : Fin 3 → Stopped.Base × Stopped.Base, avg (fun k' : X → Z ↦
          flag (PairsDisj x ∧
            ∀ j, selfCell P root k k' π m (x j).2 = selfCell P root k k' π m (x j).1)) := by
        rw [avg_finset_sum]
        exact sum_congr rfl fun m _ ↦ avg_finset_sum _ _
    _ ≤ ∑ _m : Req, ∑ _x : Fin 3 → Stopped.Base × Stopped.Base, ((2 : ℝ≥0∞) ^ 1536)⁻¹ :=
        sum_le_sum fun m _ ↦ sum_le_sum fun x _ ↦ avg_pairs_le hR m x
    _ = (2 : ℝ≥0∞) ^ (320 + 960) * ((2 : ℝ≥0∞) ^ (320 + 960 + 256))⁻¹ := by
        rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, card_req,
          card_tuples, ← mul_assoc, ← pow_add]
    _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ := two_pow_mul_inv _ _

/-- **For a fixed public pair**: `HStatic18` with more than thirty-six self-aliased bases in some
request holds for at most `2^-256` of `(π, k')`, for every `k`. -/
theorem avg_selfBad_le {P root : Bytes} (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
      flag (HStatic18 P root k k' π ∧ ¬SelfLoad36 P root k k' π)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  refine avg_le fun π ↦ ?_
  by_cases hR : HRateInj P root k π
  · exact (avg_mono fun k' ↦ flag_mono fun h ↦ pairs3_of_not_selfLoad36 h.1.2 h.2).trans
      (avg_pairs3_le hR)
  · exact avg_le fun k' ↦ by rw [flag_false fun h ↦ hR h.1.1]; exact zero_le

/-- **Self-aliases at a root depending on all coordinates**: `P` a function of `W`, the root an
arbitrary 20-byte function of `(w, (h, k, k'), π)`; at most `2^160 · 2^-256 = 2^-96`. -/
theorem avg_not_selfLoad36_rootOf_le {W : Type} [Fintype W] [Nonempty W] (P : W → Bytes)
    (rootOf : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) → Bytes)
    (hr : ∀ θ, (rootOf θ).length = N) :
    avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
        flag (HStatic18 (P θ.1) (rootOf θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
          ¬SelfLoad36 (P θ.1) (rootOf θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) ≤
      ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
  have hp (r : Stopped.Base) : avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
      flag (HStatic18 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
        ¬SelfLoad36 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) ≤
      ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    rw [avg_prod]
    refine avg_le fun w ↦ ?_
    rw [avg_prod, avg_prod]
    refine avg_le fun h ↦ ?_
    rw [avg_prod]
    refine avg_le fun k ↦ ?_
    rw [avg_comm]
    exact avg_selfBad_le (P := P w) (root := rootOfBase r) k
  have hpt (θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z))) :
      flag (HStatic18 (P θ.1) (rootOf θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
          ¬SelfLoad36 (P θ.1) (rootOf θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2) ≤
        ∑ r : Stopped.Base, flag (HStatic18 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
          ¬SelfLoad36 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2) := by
    have hl : (rootOf θ).length = 20 := hr θ
    obtain ⟨w, e⟩ : ∃ w : Stopped.Base, rootOfBase w = rootOf θ :=
      ⟨Stopped.base (vec (rootOf θ) hl), by rw [rootOfBase, Equiv.symm_apply_apply, vec_toList]⟩
    refine le_trans ?_ (single_le_sum (f := fun r : Stopped.Base ↦
      flag (HStatic18 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
        ¬SelfLoad36 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2))
      (fun _ _ ↦ zero_le) (mem_univ w))
    rw [e]
  calc _ ≤ avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
          ∑ r : Stopped.Base, flag (HStatic18 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
            ¬SelfLoad36 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) := avg_mono hpt
    _ = ∑ r : Stopped.Base, avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
          flag (HStatic18 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
            ¬SelfLoad36 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) :=
        avg_finset_sum _ _
    _ ≤ ∑ _r : Stopped.Base, ((2 : ℝ≥0∞) ^ 256)⁻¹ := sum_le_sum fun r _ ↦ hp r
    _ = (2 : ℝ≥0∞) ^ 160 * ((2 : ℝ≥0∞) ^ (160 + 96))⁻¹ := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_base]
    _ = ((2 : ℝ≥0∞) ^ 96)⁻¹ := two_pow_mul_inv _ _

/-- **`HStatic18` and at most thirty-six self-aliased bases per request at a fixed root**: they
fail for at most `2^-128 + 2^-96 + 2^-256` of `(π, k')`, for every public pair and every `k`. -/
theorem avg_not_hStatic18_selfLoad36_le {P root : Bytes} (hP : P.length = N)
    (hr : root.length = N) (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        flag (¬(HStatic18 P root k k' π ∧ SelfLoad36 P root k k' π))) ≤
      ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have hpt (π : Equiv.Perm (X × Z)) (k' : X → Z) :
      flag (¬(HStatic18 P root k k' π ∧ SelfLoad36 P root k k' π)) ≤
        flag (¬HStatic18 P root k k' π) +
          flag (HStatic18 P root k k' π ∧ ¬SelfLoad36 P root k k' π) := by
    by_cases hS : HStatic18 P root k k' π
    · rw [flag_false (not_not_intro hS), zero_add]
      exact flag_mono fun h ↦ ⟨hS, fun h' ↦ h ⟨hS, h'⟩⟩
    · rw [flag_true hS]
      exact (flag_le_one _).trans le_self_add
  calc _ ≤ avg (fun π : Equiv.Perm (X × Z) ↦
          (avg fun k' : X → Z ↦ flag (¬HStatic18 P root k k' π)) +
            avg fun k' : X → Z ↦ flag (HStatic18 P root k k' π ∧ ¬SelfLoad36 P root k k' π)) :=
        avg_mono fun π ↦ (avg_mono (hpt π)).trans_eq (avg_add _ _)
    _ = _ := avg_add _ _
    _ ≤ _ := add_le_add (avg_not_hStatic18_le hP hr k) (avg_selfBad_le k)

end leanSphincs.QuantumGame.Qrpm.Load

end
