module

public import Proof.Quantum.StaticWave.Pass

@[expose] public section

/-!
# Mean growth of a grade

A support bound on the grade of an instrument (every basis input of grade `t` is sent to
outputs of grade at most `t + c`) bounds the **diagonal expectation** of the grade, summed over
all outcomes without normalization: it grows by at most `c` times the input weight.

The argument is a layer-cake sum of tails. For each threshold `n`, every Kraus operator maps
basis inputs of grade at most `n` to outputs of grade at most `n + c`, so the output tail above
`n + c` only sees the input restricted to its tail above `n`, coherences included.
-/

namespace leanSphincs.QuantumGame.Parallel.Amortized

open IPFunctor Matrix Stopped StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

/-- The diagonal expectation of a natural grade. -/
noncomputable def mean {α : Type} [Fintype α] (g : α → ℕ) (σ : Matrix α α ℂ) : ℝ≥0∞ :=
  ∑ a, (g a : ℝ≥0∞) * ENNReal.ofReal (σ a a).re

section layer

variable {α : Type} [Fintype α]

theorem tsum_lt (k : ℕ) (x : ℝ≥0∞) : ∑' n : ℕ, (if n < k then x else 0) = k * x := by
  rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ ite_eq_right (by simpa using hn),
    Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.mp hn), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

/-- **Layer cake.** The expectation of the grade is the sum of its tail masses. -/
theorem mean_eq_tsum (g : α → ℕ) (σ : Matrix α α ℂ) :
    mean g σ = ∑' n : ℕ, diagMass {a | n < g a} σ := by
  unfold mean diagMass
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← tsum_lt]
  refine tsum_congr fun n ↦ ?_
  by_cases h : n < g a
  · rw [Set.indicator_of_mem (show a ∈ {a | n < g a} from h), ite_eq_left h]
  · rw [Set.indicator_of_notMem (show a ∉ {a | n < g a} from h), ite_eq_right h]

theorem mean_eq_zero_of_supp {g : α → ℕ} {σ : Matrix α α ℂ}
    (h : QuerySupportedOn g (Set.Iic 0) σ) : mean g σ = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : σ a a = 0
  · rw [ha, Complex.zero_re, ENNReal.ofReal_zero, mul_zero]
  · have h0 : g a = 0 := Nat.le_zero.mp (h a a ha).1
    rw [h0, Nat.cast_zero, zero_mul]

end layer

section tail

variable {J ι : Type} [Fintype J] [DecidableEq J] {Y : ι → Type} [∀ i, Fintype (Y i)]

theorem entry_conj {N : Type} [Fintype N] (M : Matrix N J ℂ) (X : Matrix J J ℂ) (b : N) :
    (M * X * Mᴴ) b b = ∑ x, (∑ y, M b y * X y x) * star (M b x) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- A Kraus operator that cannot raise a basis input of grade `≤ n` above `n + c` vanishes on
such inputs in the high rows. -/
theorem kraus_zero {N κ : Type} [Fintype N] [Fintype κ] (K : κ → Matrix N J ℂ) {gJ : J → ℕ}
    {gN : N → ℕ} {c : ℕ}
    (h : ∀ a, QuerySupportedOn gN (Set.Iic (gJ a + c))
      ((∑ k, MatrixMap.conj (K k)) (Matrix.single a a 1)))
    {n : ℕ} {b : N} {a : J} (hb : n + c < gN b) (ha : gJ a ≤ n) (k : κ) : K k b a = 0 := by
  have hz : (∑ k, MatrixMap.conj (K k) : MatrixMap J N) (Matrix.single a a 1) b b = 0 := by
    by_contra hne
    have := (h a b b hne).1
    simp only [Set.mem_Iic] at this
    omega
  have he : (∑ k, MatrixMap.conj (K k) : MatrixMap J N) (Matrix.single a a 1) b b =
      ∑ k, ((Complex.normSq (K k b a) : ℝ) : ℂ) := by
    rw [LinearMap.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MatrixMap.conj_apply, entry_conj]
    simp only [Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [Complex.mul_conj]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [he, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hz
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (K k b a)).mp hz k
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp h0

/-- **Tail transfer.** The output mass above `n + c` is at most the input mass above `n`. -/
theorem tail_le (d : DSubInstrument J ι Y) (gJ : J → ℕ) (gY : (i : ι) → Y i → ℕ) (c : ℕ)
    (h : ∀ i a, QuerySupportedOn (gY i) (Set.Iic (gJ a + c)) (d.branch i (Matrix.single a a 1)))
    (ρ : SubState J) (n : ℕ) :
    ∑' i, diagMass {b | n + c < gY i b} (d.post ρ i).matrix ≤ diagMass {a | n < gJ a} ρ.matrix := by
  let Hi : Set J := {a | n < gJ a}
  have key (i : ι) : diagMass {b | n + c < gY i b} (d.post ρ i).matrix =
      diagMass {b | n + c < gY i b} (d.post (retain Hi ρ) i).matrix := by
    obtain ⟨K, hK⟩ := d.exists_kraus_branch i
    have hz : ∀ (b : Y i) (a : J), n + c < gY i b → gJ a ≤ n → ∀ k, K k b a = 0 :=
      fun b a hb ha k ↦ kraus_zero K (gN := gY i) (fun a ↦ hK ▸ h i a) hb ha k
    unfold diagMass
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : n + c < gY i b
    · rw [Set.indicator_of_mem (show b ∈ {b | n + c < gY i b} from hb),
        Set.indicator_of_mem (show b ∈ {b | n + c < gY i b} from hb)]
      congr 2
      have hrow (k : Y i × J) (a : J) : (K k * setProj Hi) b a = K k b a := by
        rw [setProj, Matrix.mul_diagonal]
        by_cases ha : a ∈ Hi
        · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem ha, hz b a hb (not_lt.mp ha) k, zero_mul]
      simp only [DSubInstrument.matrix_post, hK, LinearMap.sum_apply,
        Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ = (MatrixMap.conj (K k) (MatrixMap.conj (setProj Hi) ρ.matrix)) b b
      rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, MatrixMap.conj_apply, MatrixMap.conj_apply,
        entry_conj, entry_conj]
      simp only [hrow]
    · rw [Set.indicator_of_notMem (show b ∉ {b | n + c < gY i b} from hb),
        Set.indicator_of_notMem (show b ∉ {b | n + c < gY i b} from hb)]
  calc ∑' i, diagMass {b | n + c < gY i b} (d.post ρ i).matrix
      = ∑' i, diagMass {b | n + c < gY i b} (d.post (retain Hi ρ) i).matrix := tsum_congr key
    _ ≤ ∑' i, wt (d.post (retain Hi ρ) i) :=
        tsum_le_tsum fun i ↦ diagMass_le _ (d.post (retain Hi ρ) i).posSemidef
    _ ≤ wt (retain Hi ρ) := sumPost d _
    _ = diagMass Hi ρ.matrix := wt_retain _ _

/-- **Mean growth.** A support charge `c` on basis inputs raises the expected grade, summed over
all outcomes, by at most `c` times the input weight. -/
theorem mean_post_le (d : DSubInstrument J ι Y) (gJ : J → ℕ) (gY : (i : ι) → Y i → ℕ) (c : ℕ)
    (h : ∀ i a, QuerySupportedOn (gY i) (Set.Iic (gJ a + c)) (d.branch i (Matrix.single a a 1)))
    (ρ : SubState J) :
    ∑' i, mean (gY i) (d.post ρ i).matrix ≤ mean gJ ρ.matrix + c * wt ρ := by
  simp only [mean_eq_tsum]
  rw [tsum_comm, ← (CompleteLattice.summable (f := fun n ↦ ∑' i,
    diagMass {b | n + c < gY i b} (d.post ρ i).matrix)).sum_add_tsum_nat_add', add_comm]
  refine add_le_add ?_ ?_
  · refine (tsum_le_tsum fun m ↦ ?_)
    have := tail_le d gJ gY c h ρ m
    simpa only [Nat.add_comm c m] using this
  · calc ∑ n ∈ Finset.range c, ∑' i, diagMass {b | n < gY i b} (d.post ρ i).matrix
        ≤ ∑ _n ∈ Finset.range c, wt ρ := Finset.sum_le_sum fun n _ ↦
          (tsum_le_tsum fun i ↦ diagMass_le _ (d.post ρ i).posSemidef).trans (sumPost d ρ)
      _ = c * wt ρ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end tail

section runtime

variable {S : QuantumOracleSpec.{0,0}} {R : QuantumRuntime S}
  {g : R.D → ℕ} {κ : S.Port → ℕ} {A B : QReg} {α : Type}

theorem single_supp {M : Type} [DecidableEq M] (q : M → ℕ) (a : M) :
    QuerySupportedOn q (Set.Iic (q a)) (Matrix.single a a (1 : ℂ)) :=
  querySupportedOn_single (Set.mem_Iic.mpr le_rfl)

/-- One query of charge at most `c`. -/
theorem mean_query (h : Prior.Growth R g κ) (i : S.Port) {c : ℕ} (hc : κ i ≤ c) (E : QReg)
    (ℓ : A ≃ S.In i × E) (ρ : SubState (A × R.D)) :
    ∑' r, mean (fun a : QReg.of (S.Out i × E) × R.D ↦ g a.2) ((R.queryStep i E ℓ).post ρ r).matrix ≤
      mean (fun a : A × R.D ↦ g a.2) ρ.matrix + c * wt ρ :=
  mean_post_le _ _ _ c (fun r a ↦ (h.query i E ℓ r (single_supp (fun a : A × R.D ↦ g a.2) a)).mono
    (Set.Iic_subset_Iic.mpr (Nat.add_le_add_left hc _))) ρ

/-- A whole computation of total charge `n`. -/
theorem mean_run (h : Prior.Growth R g κ) {x : QComp S A B α} {n : ℕ}
    (hx : IFreeM.IsChargeBound x (portCharge κ) n) (ρ : SubState (A × R.D)) :
    ∑' b, mean (fun a : B × R.D ↦ g a.2) ((R.run₂ .instruments x).post ρ b).matrix ≤
      mean (fun a : A × R.D ↦ g a.2) ρ.matrix + n * wt ρ := by
  refine mean_post_le _ _ _ n (fun r a ↦ ?_) ρ
  have hs := growth_run h hx (ρ := SubState.basis a)
    (by rw [SubState.matrix_basis]; exact single_supp (fun a : A × R.D ↦ g a.2) a) r
  rwa [DSubInstrument.matrix_post, SubState.matrix_basis] at hs

/-- A local instrument beside the oracle register keeps the expected grade. -/
theorem mean_frame {ι : Type} {Y : ι → Type} [∀ i, Fintype (Y i)] (d : DSubInstrument A ι Y)
    (ρ : SubState (A × R.D)) :
    ∑' b, mean (fun a : Y b × R.D ↦ g a.2) ((d.frame R.D).post ρ b).matrix ≤
      mean (fun a : A × R.D ↦ g a.2) ρ.matrix := by
  have h := mean_post_le (d.frame R.D) (fun a : A × R.D ↦ g a.2) (fun b (a : Y b × R.D) ↦ g a.2) 0
    (fun b a ↦ QuerySupportedOn.amplify_snd (q := g)
      (single_supp (fun a : A × R.D ↦ g a.2) a) _) ρ
  rwa [Nat.cast_zero, zero_mul, add_zero] at h

end runtime

end leanSphincs.QuantumGame.Parallel.Amortized
