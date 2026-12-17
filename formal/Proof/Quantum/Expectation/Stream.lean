module

public import Proof.CoverPotential.Price
public import Proof.CoverBound.FirstMoment

@[expose] public section

/-! The expected FORS price of a full independent kept-view stream.

A stream of `n` independent uniform kept views `s : Fin n → View` discloses the multiset of its views.
Its expected `ForsPrice.price` (`streamPrice n`) is monotone in `n`, and equals one landing factor
`2^r / 2^h` times the one-dimensional binomial expectation

    E[(1 - (1 - 2^-a)^M)^k],   M ~ Binomial(n, 2^-r),

where `M` is the number of streamed views at the target's index (`coverLoad`). Given the load, the `k`
leaf sequences are independent, and each covers the target leaf with the first moment
`H0.Ψ1R M = 1 - (1 - 2^-a)^M` of one tree. -/

open ENNReal Finset OracleComp OracleSpec

namespace leanSphincs.Quantum.Expectation

open leanSphincs.Security leanSphincs.Security.ForsPrice leanSphincs.Security.H0
  leanSphincs.Base.Domination

/-! ### Real averages over finite types -/

section Avg

theorem avgR_congr_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ) :
    avgR (fun a => g (e a)) = avgR g := by
  unfold avgR
  rw [Fintype.card_congr e, Equiv.sum_comp e g]

theorem avgR_prod {α β : Type} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    avgR g = avgR fun a => avgR fun b => g (a, b) := by
  unfold avgR
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, mul_inv, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem avgR_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avgR (fun a => avgR fun b => f a b) = avgR fun b => avgR fun a => f a b := by
  unfold avgR
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Independent coordinates: the average of a product of coordinate functions is the product of their
averages. -/
theorem avgR_pi_prod {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] (g : ι → Y → ℝ) :
    avgR (fun f : ι → Y => ∏ i, g i (f i)) = ∏ i, avgR (g i) := by
  unfold avgR
  rw [Finset.prod_mul_distrib, Fintype.prod_sum (fun i y => g i y), Finset.prod_inv_distrib,
    Fintype.card_fun, Nat.cast_pow, Finset.prod_const, Finset.card_univ]

theorem toReal_freshAvg {α : Type} [Fintype α] (g : α → ℝ≥0∞) (hg : ∀ a, g a ≠ ⊤) :
    (freshAvg (univ : Finset α) g).toReal = avgR fun a => (g a).toReal := by
  unfold freshAvg avgR
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun a _ => hg a,
    Finset.card_univ]

theorem freshAvg_succ {V : Type} [Fintype V] (n : ℕ) (g : (Fin (n + 1) → V) → ℝ≥0∞) :
    freshAvg (univ : Finset (Fin (n + 1) → V)) g =
      freshAvg (univ : Finset V) fun v => freshAvg (univ : Finset (Fin n → V)) fun t => g (Fin.cons v t) := by
  let e : V × (Fin n → V) ≃ (Fin (n + 1) → V) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun s => (s 0, Fin.tail s)
      left_inv := fun p => by simp
      right_inv := fun s => Fin.cons_self_tail s }
  unfold freshAvg
  rw [Finset.card_univ, Finset.card_univ, Finset.card_univ, ← Fintype.card_congr e, Fintype.card_prod,
    ← Equiv.sum_comp e g, Fintype.sum_prod_type, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc,
    Finset.mul_sum]
  rfl

end Avg

variable [Params]

/-! ### The stream and its expected price -/

/-- The multiset of kept views disclosed by a stream. -/
def disclosedOf {n : ℕ} (s : Fin n → View) : Multiset View := (List.ofFn s : Multiset View)

/-- The expected price of `n` independent uniform kept views. -/
noncomputable def streamPrice (n : ℕ) : ℝ≥0∞ :=
  freshAvg (univ : Finset (Fin n → View)) fun s => price (disclosedOf s)

theorem disclosedOf_le_cons {n : ℕ} (v : View) (t : Fin n → View) :
    disclosedOf t ≤ disclosedOf (Fin.cons v t : Fin (n + 1) → View) := by
  unfold disclosedOf
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Multiset.cons_coe]
  exact Multiset.le_cons_self _ _

/-- One more independent kept view does not lower the expected price. -/
theorem streamPrice_le_succ (n : ℕ) : streamPrice n ≤ streamPrice (n + 1) := by
  unfold streamPrice
  rw [freshAvg_succ]
  calc freshAvg (univ : Finset (Fin n → View)) (fun s => price (disclosedOf s))
      = freshAvg (univ : Finset View) fun _ =>
          freshAvg (univ : Finset (Fin n → View)) fun s => price (disclosedOf s) :=
        (freshAvg_const _ Finset.univ_nonempty _).symm
    _ ≤ _ := freshAvg_mono _ fun v _ => freshAvg_mono _ fun t _ =>
        price_mono _ _ (disclosedOf_le_cons v t)

theorem streamPrice_mono : Monotone streamPrice := monotone_nat_of_le_succ streamPrice_le_succ

theorem streamPrice_ne_top (n : ℕ) : streamPrice n ≠ ⊤ := by
  unfold streamPrice freshAvg
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast Finset.univ_nonempty.card_pos.ne'))
    (ENNReal.sum_ne_top.2 fun s _ => price_ne_top _)

/-- The expected price as an expectation over the uniform sampler of streams. -/
theorem streamPrice_eq_uniformSample (n : ℕ) :
    ∑ s : Fin n → View, Pr{let x ← ($ᵗ (Fin n → View) : ProbComp (Fin n → View))}[x = s] *
        price (disclosedOf s) = streamPrice n := by
  unfold streamPrice freshAvg
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, Finset.card_univ, ← Finset.mul_sum]

/-! ### The binomial load law -/

/-- `E[(1 - (1 - 1/2^a)^M)^k]` for `M ~ Binomial(n, 1/B)`. -/
noncomputable def coverLoad (B n : ℕ) : ℝ :=
  ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (1 / (B : ℝ)) ^ m * (1 - 1 / (B : ℝ)) ^ (n - m) *
    (1 - (1 - 1 / leavesR) ^ m) ^ forsTrees

/-- The load expectation in terms of the one-tree first moment `Ψ1R`: given the load `m`, the `k` trees
are covered independently, each with probability `Ψ1R m`. -/
theorem coverLoad_eq_Ψ1R (B n : ℕ) :
    coverLoad B n = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (1 / (B : ℝ)) ^ m * (1 - 1 / (B : ℝ)) ^ (n - m) *
      Ψ1R m ^ forsTrees := by
  simp only [coverLoad, Ψ1R_eq]

/-- The number of streamed indices equal to `i`. -/
def load {B n : ℕ} (i : Fin B) (idx : Fin n → Fin B) : ℕ := (univ.filter fun j => idx j = i).card

/-- `#{idx : Fin n → Fin B | idx⁻¹(i) = J} = (B - 1)^(n - |J|)`. -/
theorem sum_filter_eq {B n : ℕ} (i : Fin B) (J : Finset (Fin n)) :
    ∑ idx : Fin n → Fin B, (if (univ.filter fun j => idx j = i) = J then (1 : ℝ) else 0) =
      ((B : ℝ) - 1) ^ (n - J.card) := by
  have hind : ∀ idx : Fin n → Fin B,
      (if (univ.filter fun j => idx j = i) = J then (1 : ℝ) else 0) =
        ∏ j, if (idx j = i ↔ j ∈ J) then (1 : ℝ) else 0 := fun idx => by
    rw [Fintype.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h j
      rw [← h, Finset.mem_filter]
      simp
    · intro h
      ext j
      rw [Finset.mem_filter]
      simp [h j]
  simp only [hind]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Fin B) => if (b = i ↔ j ∈ J) then (1 : ℝ) else 0)]
  have hfac : ∀ j : Fin n, (∑ b : Fin B, if (b = i ↔ j ∈ J) then (1 : ℝ) else 0) =
      if j ∈ J then 1 else ((B : ℝ) - 1) := fun j => by
    by_cases hj : j ∈ J
    · simp only [hj, iff_true, ite_true]
      rw [Finset.sum_ite_eq' univ i, ite_eq_left (Finset.mem_univ i)]
    · simp only [hj, iff_false, ite_false]
      have h1 : ∀ b : Fin B, (if ¬b = i then (1 : ℝ) else 0) = 1 - if b = i then 1 else 0 :=
        fun b => by split_ifs <;> simp_all
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [Finset.sum_ite_eq' univ i, ite_eq_left (Finset.mem_univ i)]
  simp only [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [show (univ.filter fun j : Fin n => j ∉ J) = Jᶜ by ext; simp, Finset.card_compl, Fintype.card_fin]

/-- The index of a uniform stream hits a fixed index `M ~ Binomial(n, 1/B)` times. -/
theorem avgR_load {B n : ℕ} (hB : 0 < B) (i : Fin B) (g : ℕ → ℝ) :
    avgR (fun idx : Fin n → Fin B => g (load i idx)) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (1 / (B : ℝ)) ^ m * (1 - 1 / (B : ℝ)) ^ (n - m) * g m := by
  have hsplit : ∀ idx : Fin n → Fin B, g (load i idx) =
      ∑ J ∈ (univ : Finset (Fin n)).powerset,
        if (univ.filter fun j => idx j = i) = J then g J.card else 0 := fun idx => by
    rw [Finset.sum_ite_eq univ.powerset, ite_eq_left (Finset.mem_powerset.2 (Finset.subset_univ _))]
    rfl
  unfold avgR
  simp only [hsplit]
  rw [Finset.sum_comm]
  have hcount : ∀ J : Finset (Fin n), (∑ idx : Fin n → Fin B,
      if (univ.filter fun j => idx j = i) = J then g J.card else 0) =
        g J.card * ((B : ℝ) - 1) ^ (n - J.card) := fun J => by
    rw [← sum_filter_eq i J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs <;> simp
  simp only [hcount]
  have hpow := Finset.sum_powerset_apply_card (fun m => g m * ((B : ℝ) - 1) ^ (n - m))
    (x := (univ : Finset (Fin n)))
  simp only [Finset.card_univ, Fintype.card_fin] at hpow
  rw [hpow, Finset.mul_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_pow, one_sub_div hBr, div_pow, div_pow, pow_add]
  field_simp
  ring

/-- One tree, given the load: the target leaf is among the leaves of the views at its index. -/
theorem avgR_tree {n : ℕ} {B : ℕ} (i : Fin B) (idx : Fin n → Fin B) (c : FLeaf) :
    avgR (fun z : Fin n → FLeaf => if ∃ j, idx j = i ∧ z j = c then (1 : ℝ) else 0) =
      1 - (1 - 1 / leavesR) ^ load i idx := by
  have hind : ∀ z : Fin n → FLeaf, (if ∃ j, idx j = i ∧ z j = c then (1 : ℝ) else 0) =
      1 + (-1) * ∏ j, (if idx j = i then missR c (z j) else 1) := fun z => by
    by_cases h : ∃ j, idx j = i ∧ z j = c
    · obtain ⟨j, hj, hz⟩ := h
      rw [ite_eq_left ⟨j, hj, hz⟩, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, missR, hz])]
      ring
    · rw [ite_eq_right h, Finset.prod_eq_one fun j _ => ?_]
      · ring
      · split_ifs with hj
        · exact ite_eq_right fun hz => h ⟨j, hj, hz⟩
        · rfl
  simp only [hind]
  rw [avgR_add, avgR_const, avgR_const_mul,
    avgR_pi_prod (fun j y => if idx j = i then missR c y else 1)]
  have hfac : ∀ j, avgR (fun y : FLeaf => if idx j = i then missR c y else 1) =
      if idx j = i then 1 - 1 / leavesR else 1 := fun j => by
    split_ifs
    · exact avgR_missR c
    · exact avgR_const 1
  simp only [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  unfold load
  ring

/-- The cover indicator of a target as a product over the trees. -/
theorem witness_toReal {n : ℕ} (target : View) (s : Fin n → View) :
    (witness target (disclosedOf s)).toReal =
      ∏ κ, if ∃ j, (s j).1 = target.1 ∧ (s j).2 κ = target.2 κ then (1 : ℝ) else 0 := by
  classical
  rw [Fintype.prod_boole]
  unfold witness CoverAll TreeCovered disclosedOf
  have hiff : (∀ κ, ∃ v ∈ (List.ofFn s : Multiset View), v.1 = target.1 ∧ v.2 κ = target.2 κ) ↔
      ∀ κ, ∃ j, (s j).1 = target.1 ∧ (s j).2 κ = target.2 κ := by
    simp only [Multiset.mem_coe, List.mem_ofFn]
    constructor
    · intro h κ
      obtain ⟨v, ⟨j, rfl⟩, h1, h2⟩ := h κ
      exact ⟨j, h1, h2⟩
    · intro h κ
      obtain ⟨j, h1, h2⟩ := h κ
      exact ⟨s j, ⟨j, rfl⟩, h1, h2⟩
  by_cases h : ∀ κ, ∃ j, (s j).1 = target.1 ∧ (s j).2 κ = target.2 κ
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, ENNReal.toReal_one]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, ENNReal.toReal_zero]

/-- A fixed target is covered by a uniform stream with the binomial load probability. -/
theorem avgR_witness (n : ℕ) (target : View) :
    avgR (fun s : Fin n → View => (witness target (disclosedOf s)).toReal) =
      coverLoad (2 ^ subtreeHeight) n := by
  let e : (Fin n → Fin (2 ^ subtreeHeight)) × (Fin n → FTree → FLeaf) ≃ (Fin n → View) :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun s => (fun j => (s j).1, fun j => (s j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let swap : (FTree → Fin n → FLeaf) ≃ (Fin n → FTree → FLeaf) :=
    { toFun := fun y j κ => y κ j
      invFun := fun x κ j => x j κ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [witness_toReal]
  rw [← avgR_congr_equiv e, avgR_prod]
  have hleaves : ∀ idx : Fin n → Fin (2 ^ subtreeHeight),
      avgR (fun x : Fin n → FTree → FLeaf =>
        ∏ κ, if ∃ j, ((e (idx, x)) j).1 = target.1 ∧ ((e (idx, x)) j).2 κ = target.2 κ then (1 : ℝ) else 0) =
        (1 - (1 - 1 / leavesR) ^ load target.1 idx) ^ forsTrees := fun idx => by
    rw [← avgR_congr_equiv swap]
    change avgR (fun y : FTree → Fin n → FLeaf =>
      ∏ κ, if ∃ j, idx j = target.1 ∧ y κ j = target.2 κ then (1 : ℝ) else 0) = _
    rw [avgR_pi_prod (fun (κ : FTree) (z : Fin n → FLeaf) =>
      if ∃ j, idx j = target.1 ∧ z j = target.2 κ then (1 : ℝ) else 0)]
    simp only [avgR_tree]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hleaves]
  exact avgR_load (Nat.two_pow_pos _) target.1 fun m => (1 - (1 - 1 / leavesR) ^ m) ^ forsTrees

theorem landing_toReal :
    landing.toReal = (2 : ℝ) ^ subtreeHeight / 2 ^ totalHeight := by
  unfold landing
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2 : ℝ) ^ totalHeight = 2 ^ subtreeHeight * 2 ^ (totalHeight - subtreeHeight) := by
    rw [← pow_add, Nat.add_sub_cancel' Params.subtreeHeight_le]
  rw [h]
  field_simp

/-- **The single-user stream identity.** The expected price of `n` independent uniform kept views is
`(2^r / 2^h) · E[(1 - (1 - 2^-a)^M)^k]` with `M ~ Binomial(n, 2^-r)`. -/
theorem streamPrice_toReal (n : ℕ) :
    (streamPrice n).toReal = (2 : ℝ) ^ subtreeHeight / 2 ^ totalHeight * coverLoad (2 ^ subtreeHeight) n := by
  unfold streamPrice
  rw [toReal_freshAvg _ fun s => price_ne_top _]
  have hprice : ∀ s : Fin n → View, (price (disclosedOf s)).toReal =
      landing.toReal * avgR fun target : View => (witness target (disclosedOf s)).toReal := fun s => by
    unfold price
    rw [ENNReal.toReal_mul, toReal_freshAvg _ fun t => witness_ne_top t _]
  simp only [hprice]
  rw [avgR_const_mul, avgR_comm, landing_toReal]
  simp only [avgR_witness]
  rw [avgR_const]

theorem streamPrice_eq (n : ℕ) :
    streamPrice n = ENNReal.ofReal ((2 : ℝ) ^ subtreeHeight / 2 ^ totalHeight * coverLoad (2 ^ subtreeHeight) n) := by
  rw [← streamPrice_toReal, ENNReal.ofReal_toReal (streamPrice_ne_top n)]

theorem coverLoad_mono : Monotone (coverLoad (2 ^ subtreeHeight)) := by
  intro n n' h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ subtreeHeight / 2 ^ totalHeight := by positivity
  have := ENNReal.toReal_mono (streamPrice_ne_top n') (streamPrice_mono h)
  rw [streamPrice_toReal, streamPrice_toReal] at this
  exact le_of_mul_le_mul_left this hpos

end leanSphincs.Quantum.Expectation
