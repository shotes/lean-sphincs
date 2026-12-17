module

public import Proof.Qrpm.Parallel.FreshH
public import Proof.Qrpm.Parallel.Mixed
public import Proof.Qrpm.Parallel.Pivotal

@[expose] public section

/-!
# The fresh transition of one mixed sublayer

For a port vector `b : Fin P → SpongePort` the sublayer `portOp C (layerRead read b)` is the
product of its three port groups, `h` first (`portOp_layerRead_eq_groups`). The event `B` of the
table register is arbitrary; the hypotheses are scalar, one port at a time:

* `h` is local: `B s ↔ ∃ z, badH z s` with `CellLocal C (read .h) badH`;
* `k`, `k'` have positive witnesses of at most `m` rows (`PortWitness`);
* each port has its graded good-to-bad fraction `εh`, `εk`, `εk'` at grades `≤ N + P`
  (`ScalarFreshAt`) and raises the grade by at most one (`GrowsBy`); responses of `k`, `k'` have
  exponent two.

**Group `k` or `k'`** (`groupStep_layerOp_pivot`). After the response subtraction the group is
the product of the commuting Hermitian involutions `W j` of `Duplicates`, and the pivotal
interpolation bound (`trace_bad_conj_prod_le`) gives a group step of amplitude
`(π/2) √(m n ε)` for `n` wires.

**The sublayer** (`groupStep_portOp_layerRead`). On every positive semidefinite input supported on
grades `≤ N`,

`√mass_B(V ρ V†) ≤ √mass_B(ρ) + (√(n_h εh) + (π/2)√(m n_k εk) + (π/2)√(m n_k' εk')) √tr ρ`,

and `V` raises the grade by at most `P` on any input (`growsBy_portOp_layerRead`). With `m = 28`
and `εh + 112 εk + 112 εk' ≤ r` the amplitude is at most `√(P r)` (`groupStep_portOp_layerRead_le`):
Cauchy–Schwarz on the three counts, `π/2 ≤ 2`. No hypothesis on the address tuple: repeated
addresses, equal numeric keys in different ports, empty groups and `P = 0` are included.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Parallel

/-! ## Support from one side -/

section side

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem querySupportedOn_of_col {g : Ω → ℕ} {N : ℕ} {σ : Matrix Ω Ω ℂ} (hσ : σ.PosSemidef)
    (h : ∀ ω' ω, σ ω' ω ≠ 0 → g ω ≤ N) : QuerySupportedOn g (Set.Iic N) σ := by
  intro ω' ω hne
  refine ⟨Set.mem_Iic.mpr (h ω ω' fun h0 ↦ hne ?_), Set.mem_Iic.mpr (h ω' ω hne)⟩
  rw [← hσ.isHermitian.apply ω' ω, h0, star_zero]

theorem growsBy_submatrix {Ω' : Type} [Fintype Ω'] [DecidableEq Ω'] {g : Ω' → ℕ} {k : ℕ}
    {V : Matrix Ω' Ω' ℂ} (h : GrowsBy g k V) (e : Ω ≃ Ω') :
    GrowsBy (g ∘ e) k (V.submatrix e e) :=
  fun ω' ω hne ↦ h (e ω') (e ω) hne

theorem conjTranspose_submatrix_mul_self {Ω' : Type} [Fintype Ω'] [DecidableEq Ω']
    {V : Matrix Ω' Ω' ℂ} (h : Vᴴ * V = 1) (e : Ω ≃ Ω') :
    (V.submatrix e e)ᴴ * V.submatrix e e = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]

theorem ScalarFreshAt.mono {A Y S : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [Fintype S] [DecidableEq S] [AddCommGroup Y] {C : Matrix S S ℂ}
    {read : S → A → Y} {B : S → Prop} {g : S → ℕ} {N N' : ℕ} {r : ℝ}
    (h : ScalarFreshAt C read B g N' r) (hN : N ≤ N') : ScalarFreshAt C read B g N r :=
  fun σ hσ hB hg ↦ h σ hσ hB (hg.mono (Set.Iic_subset_Iic.mpr hN))

end side

/-! ## The nonlocal group -/

section pivot

variable {P : ℕ} {A Y E S : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [AddCommGroup Y]
  (C : Matrix S S ℂ) (read : S → A → Y) (B : S → Prop) (g : S → ℕ)

theorem commute_indS_subOp :
    Commute (ind fun ω : Lane P A Y E × S ↦ B ω.2) (subOp (S := S)) :=
  commute_ind_of_keeps fun ω ω' h ↦ by
    have he := congrArg Prod.snd (keeps_subOp ω ω' h)
    simp only at he
    rw [he]

/-- **The nonlocal group step**: `P` calls of a port with positive witnesses of at most `m` rows,
graded fresh fraction `ε` at grades `≤ N + P` and responses of exponent two form a group step of
amplitude `(π/2) √(m P ε)` at grades `≤ N`. -/
theorem groupStep_layerOp_pivot (hC : C * C = 1) (hCh : Cᴴ = C) (h2 : ∀ y : Y, y + y = 0)
    (hg : GrowsBy (fun x : (A × Y) × S ↦ g x.2) 1 (portOp C read)) {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ScalarFreshAt C read B g (N + P) ε) {wit : S → Finset A}
    (hwit : PortWitness C read B wit) {m : ℕ} (hm : ∀ s, (wit s).card ≤ m) :
    GroupStep (layerOp (P := P) (E := E) C (allRead read)) (fun ω ↦ B ω.2) (fun ω ↦ g ω.2) N
      (Real.pi / 2 * √(m * P * ε)) := by
  classical
  have ha : 0 ≤ Real.pi / 2 * √(m * P * ε) := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine groupStep_of_good (conjTranspose_layerOp_mul_self hC hCh _) _ _ N ha
    fun τ hτ hB hτg ↦ ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hF := subOp_mul_layerOp_allRead (P := P) (E := E) C read
  have hV : layerOp (E := E) C (allRead (P := P) read) =
      (subOp (S := S))ᴴ * ((List.ofFn (repW (E := E) C read)).prod * subOp) := by
    calc layerOp (E := E) C (allRead (P := P) read)
        = (subOp (S := S))ᴴ * subOp * layerOp C (allRead read) := by
          rw [conjTranspose_subOp_mul_self, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hF, prod_repW read hC]
  have hc := commute_indS_subOp (P := P) (A := A) (Y := Y) (E := E) B
  have hc' : Commute (ind fun ω : Lane P A Y E × S ↦ B ω.2) (subOp (S := S))ᴴ := by
    have h := congrArg conjTranspose hc.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_ind] at h
    exact h.symm
  have hFτ : (MatrixMap.conj (subOp (S := S)) τ).PosSemidef := posSemidef_conj _ hτ
  have hFB : ind (fun ω : Lane P A Y E × S ↦ B ω.2) * MatrixMap.conj (subOp (S := S)) τ = 0 := by
    rw [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc
      subOp, hB, Matrix.mul_zero, Matrix.zero_mul]
  have hFg : QuerySupportedOn (fun ω : Lane P A Y E × S ↦ g ω.2) (Set.Iic N)
      (MatrixMap.conj (subOp (S := S)) τ) := by
    have h := querySupportedOn_conj (growsBy_subOp (P := P) (A := A) (Y := Y) (E := E) g) hτg
    rwa [Nat.add_zero] at h
  rw [hV, trace_mul_conj_mul_of_commute hc' (by
      rw [conjTranspose_conjTranspose]; exact subOp_mul_conjTranspose_self),
    MatrixMap.conj_mul, LinearMap.comp_apply]
  have key := trace_bad_conj_prod_le (repW (E := E) C read) (conjTranspose_repW read hCh h2)
    (repW_mul_self read hC h2) (commute_repW read hC) (fun ω : Lane P A Y E × S ↦ B ω.2)
    (fun ω ↦ g ω.2) N (fun i ω' ω h ↦ growsBy_repW read g hC hg i ω' ω h) hε
    (fun i σ hσ hσB hσg ↦ trace_bad_conj_repW_le read B g hC hs i hσ hσB
      (querySupportedOn_of_col hσ hσg))
    m (fun ω' hω' ↦ by convert card_repW_le read B hC hwit hm ω' hω')
    hFτ hFB (fun ω' ω h ↦ Set.mem_Iic.mp (hFg ω' ω h).2)
  rw [trace_conj_of_isometry conjTranspose_subOp_mul_self] at key
  refine key.trans (le_of_eq ?_)
  ring

end pivot

/-! ## The mixed sublayer -/

section mixed

open Round

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S] {P : ℕ}

theorem cnt_add_cnt_add_cnt (b : Fin P → SpongePort) : cnt b .h + cnt b .k + cnt b .k' = P := by
  simp only [cnt, Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ j : Fin P, ((if b j = .h then 1 else 0) + (if b j = .k then 1 else 0) +
        (if b j = .k' then 1 else 0))
      = ∑ _j : Fin P, 1 := Finset.sum_congr rfl fun j _ ↦ by cases b j <;> simp
    _ = P := by simp

/-- **The grade growth of a sublayer**: at most `P`, on any input. -/
theorem growsBy_portOp_layerRead (b : Fin P → SpongePort) {C : Matrix S S ℂ} (hC : C * C = 1)
    (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i) (g : S → ℕ)
    (hg : ∀ p, GrowsBy (fun x : (Addr X Z p × Resp X Z p) × S ↦ g x.2) 1 (portOp C (read p))) :
    GrowsBy (fun ω : Round.Lane X Z b × S ↦ g ω.2) P (portOp C (layerRead read b)) := by
  have hG : ∀ p, GrowsBy (fun ω : Round.Lane X Z b × S ↦ g ω.2) (cnt b p) (groupOp C read b p) :=
    fun p ↦ growsBy_submatrix (growsBy_layerOp_allRead (read p) g hC (hg p)) (groupEquiv b p)
  rw [portOp_layerRead_eq_groups b hC]
  have hP := cnt_add_cnt_add_cnt b
  exact (growsBy_mul (growsBy_mul (hG .k') (hG .k)) (hG .h)).mono (by omega)

theorem conjTranspose_mul_mul_self {Ω : Type} [Fintype Ω] [DecidableEq Ω] {A B : Matrix Ω Ω ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

theorem unitary_groupOp (b : Fin P → SpongePort) {C : Matrix S S ℂ} (hC : C * C = 1)
    (hCh : Cᴴ = C) (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i) (p : SpongePort) :
    (groupOp C read b p)ᴴ * groupOp C read b p = 1 :=
  conjTranspose_submatrix_mul_self (conjTranspose_layerOp_mul_self hC hCh _) _

/-- **The fresh transition of one mixed sublayer.** -/
theorem groupStep_portOp_layerRead (b : Fin P → SpongePort) {C : Matrix S S ℂ} (hC : C * C = 1)
    (hCh : Cᴴ = C) (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i) (B : S → Prop)
    (g : S → ℕ) (N : ℕ)
    (hg : ∀ p, GrowsBy (fun x : (Addr X Z p × Resp X Z p) × S ↦ g x.2) 1 (portOp C (read p)))
    (h2 : ∀ z : Z, z + z = 0)
    (badH : Z → S → Prop) (hB : ∀ s, B s ↔ ∃ z, badH z s)
    (hloc : CellLocal C (read .h) badH)
    {εh εk εk' : ℝ} (hεh : 0 ≤ εh) (hεk : 0 ≤ εk) (hεk' : 0 ≤ εk')
    (hsh : ScalarFreshAt C (read .h) B g (N + P) εh)
    (hsk : ScalarFreshAt C (read .k) B g (N + P) εk)
    (hsk' : ScalarFreshAt C (read .k') B g (N + P) εk')
    {m : ℕ} {wk wk' : S → Finset X}
    (hwk : PortWitness C (read .k) B wk) (hmk : ∀ s, (wk s).card ≤ m)
    (hwk' : PortWitness C (read .k') B wk') (hmk' : ∀ s, (wk' s).card ≤ m) :
    GroupStep (portOp C (layerRead read b)) (fun ω ↦ B ω.2) (fun ω ↦ g ω.2) N
      (√(cnt b .h * εh) + Real.pi / 2 * √(m * cnt b .k * εk) +
        Real.pi / 2 * √(m * cnt b .k' * εk')) := by
  have hBeq : B = fun s ↦ ∃ z, badH z s := funext fun s ↦ propext (hB s)
  subst hBeq
  have hP := cnt_add_cnt_add_cnt b
  -- the three group steps on the sublayer register
  have sh : GroupStep (groupOp C read b .h) (fun ω ↦ ∃ z, badH z ω.2) (fun ω ↦ g ω.2) N
      √(cnt b .h * εh) :=
    (groupStep_layerOp_local (P := cnt b .h) (E := Rest X Z b .h) C (read .h) badH g hC hCh hloc
      hεh (hsh.mono (by omega))).submatrix (groupEquiv b .h)
  have sk : GroupStep (groupOp C read b .k) (fun ω ↦ ∃ z, badH z ω.2) (fun ω ↦ g ω.2)
      (N + cnt b .h) (Real.pi / 2 * √(m * cnt b .k * εk)) :=
    (groupStep_layerOp_pivot (P := cnt b .k) (E := Rest X Z b .k) C (read .k)
      (fun s ↦ ∃ z, badH z s) g hC hCh h2 (hg .k) hεk (hsk.mono (by omega)) hwk hmk).submatrix
      (groupEquiv b .k)
  have sk' : GroupStep (groupOp C read b .k') (fun ω ↦ ∃ z, badH z ω.2) (fun ω ↦ g ω.2)
      (N + cnt b .h + cnt b .k) (Real.pi / 2 * √(m * cnt b .k' * εk')) :=
    (groupStep_layerOp_pivot (P := cnt b .k') (E := Rest X Z b .k') C (read .k')
      (fun s ↦ ∃ z, badH z s) g hC hCh h2 (hg .k') hεk' (hsk'.mono (by omega)) hwk'
      hmk').submatrix (groupEquiv b .k')
  have gh : GrowsBy (fun ω : Round.Lane X Z b × S ↦ g ω.2) (cnt b .h) (groupOp C read b .h) :=
    growsBy_submatrix (growsBy_layerOp_allRead (read .h) g hC (hg .h)) (groupEquiv b .h)
  have gk : GrowsBy (fun ω : Round.Lane X Z b × S ↦ g ω.2) (cnt b .k) (groupOp C read b .k) :=
    growsBy_submatrix (growsBy_layerOp_allRead (read .k) g hC (hg .k)) (groupEquiv b .k)
  rw [portOp_layerRead_eq_groups b hC, Matrix.mul_assoc]
  have shk := sh.comp sk (unitary_groupOp b hC hCh read .h) gh (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have sk'' : GroupStep (groupOp C read b .k') (fun ω ↦ ∃ z, badH z ω.2) (fun ω ↦ g ω.2)
      (N + (cnt b .h + cnt b .k)) (Real.pi / 2 * √(m * cnt b .k' * εk')) := by
    rw [← add_assoc]
    exact sk'
  exact shk.comp sk''
    (conjTranspose_mul_mul_self (unitary_groupOp b hC hCh read .k)
      (unitary_groupOp b hC hCh read .h))
    ((growsBy_mul gk gh).mono (by omega)) (by positivity)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

/-- **The sublayer bound with combined constant**: with witnesses of at most `28` rows and
`εh + 112 εk + 112 εk' ≤ r`, the amplitude is at most `√(P r)`. -/
theorem amplitude_le (b : Fin P → SpongePort) {m : ℕ} (hm : m ≤ 28) {εh εk εk' r : ℝ}
    (hεh : 0 ≤ εh) (hεk : 0 ≤ εk) (hεk' : 0 ≤ εk') (hr : εh + 112 * εk + 112 * εk' ≤ r) :
    √(cnt b .h * εh) + Real.pi / 2 * √(m * cnt b .k * εk) +
        Real.pi / 2 * √(m * cnt b .k' * εk') ≤ √(P * r) := by
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have hpi0 : 0 ≤ Real.pi / 2 := by positivity
  have hm' : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hone : ∀ (n : ℕ) {ε : ℝ}, 0 ≤ ε →
      Real.pi / 2 * √(m * n * ε) ≤ √(n : ℝ) * √(112 * ε) := by
    intro n ε hε
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    calc Real.pi / 2 * √(m * n * ε) ≤ 2 * √(28 * n * ε) :=
          mul_le_mul hpi (Real.sqrt_le_sqrt (by gcongr)) (Real.sqrt_nonneg _) (by norm_num)
      _ = √(n * (112 * ε)) := by
          rw [show (n : ℝ) * (112 * ε) = 2 ^ 2 * (28 * n * ε) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (28 * n * ε),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 3))
    (f := ![(cnt b .h : ℝ), cnt b .k, cnt b .k']) (g := ![εh, 112 * εk, 112 * εk'])
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp <;> positivity)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcs
  have hP : ((cnt b .h : ℝ) + cnt b .k + cnt b .k') = P := by
    exact_mod_cast cnt_add_cnt_add_cnt b
  rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg P)] at hcs
  calc √(cnt b .h * εh) + Real.pi / 2 * √(m * cnt b .k * εk) +
        Real.pi / 2 * √(m * cnt b .k' * εk')
      ≤ √(cnt b .h : ℝ) * √εh + √(cnt b .k : ℝ) * √(112 * εk) +
          √(cnt b .k' : ℝ) * √(112 * εk') := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        exact add_le_add (add_le_add le_rfl (hone _ hεk)) (hone _ hεk')
    _ ≤ √(P * (εh + 112 * εk + 112 * εk')) := hcs
    _ ≤ √(P * r) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg P))

/-- **The fresh transition of one mixed sublayer, combined constant**: for every positive
semidefinite `ρ` supported on grades `≤ N`,
`√mass_B(V ρ V†) ≤ √mass_B(ρ) + √(P r tr ρ)`. -/
theorem rpow_mass_portOp_layerRead_le (b : Fin P → SpongePort) {C : Matrix S S ℂ}
    (hC : C * C = 1) (hCh : Cᴴ = C) (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i)
    (B : S → Prop) (g : S → ℕ) (N : ℕ)
    (hg : ∀ p, GrowsBy (fun x : (Addr X Z p × Resp X Z p) × S ↦ g x.2) 1 (portOp C (read p)))
    (h2 : ∀ z : Z, z + z = 0)
    (badH : Z → S → Prop) (hB : ∀ s, B s ↔ ∃ z, badH z s)
    (hloc : CellLocal C (read .h) badH)
    {εh εk εk' r : ℝ} (hεh : 0 ≤ εh) (hεk : 0 ≤ εk) (hεk' : 0 ≤ εk')
    (hr : εh + 112 * εk + 112 * εk' ≤ r)
    (hsh : ScalarFreshAt C (read .h) B g (N + P) εh)
    (hsk : ScalarFreshAt C (read .k) B g (N + P) εk)
    (hsk' : ScalarFreshAt C (read .k') B g (N + P) εk')
    {wk wk' : S → Finset X}
    (hwk : PortWitness C (read .k) B wk) (hmk : ∀ s, (wk s).card ≤ 28)
    (hwk' : PortWitness C (read .k') B wk') (hmk' : ∀ s, (wk' s).card ≤ 28)
    {ρ : Matrix (Round.Lane X Z b × S) (Round.Lane X Z b × S) ℂ} (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun ω : Round.Lane X Z b × S ↦ g ω.2) (Set.Iic N) ρ) :
    mass (fun ω ↦ B ω.2) (MatrixMap.conj (portOp C (layerRead read b)) ρ) ^ (2⁻¹ : ℝ) ≤
      mass (fun ω ↦ B ω.2) ρ ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (P * r) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  have hs := groupStep_portOp_layerRead b hC hCh read B g N hg h2 badH hB hloc hεh hεk hεk' hsh
    hsk hsk' hwk hmk hwk' hmk' ρ hρ hρg
  have hPr : 0 ≤ (P : ℝ) * r := mul_nonneg (Nat.cast_nonneg P)
    ((by positivity : (0 : ℝ) ≤ εh + 112 * εk + 112 * εk').trans hr)
  refine hs.trans (add_le_add le_rfl ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_rpow_of_nonneg hPr (by norm_num), show (2⁻¹ : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (amplitude_le b le_rfl hεh hεk hεk' hr)) zero_le

end mixed

/-! ## The hardwired sublayer -/

section hardwired

open Round

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] [Fintype M] [DecidableEq M] {P : ℕ}

theorem hwProjector_eq_ind (B : Set (HwReg X Z M)) [DecidablePred (· ∈ B)] :
    hwProjector B = ind fun s ↦ s ∈ B := by
  ext s' s
  by_cases he : s' = s
  · subst he
    by_cases hb : s' ∈ B <;> simp [hwProjector, labelProjector, ind_apply, hb]
  · simp [hwProjector, labelProjector, ind_apply, he]

/-- **The hardwired sublayer**: `hwPort (layerRead read b)` on the register of the sublayer and
the hardwired register, for an event `B` of the hardwired register. For a positive semidefinite
`ρ` supported on database grades `≤ N` (grade function `g` arbitrary),
`√mass_B(V ρ V†) ≤ √mass_B(ρ) + √(P r tr ρ)`. -/
theorem rpow_potential_hwPort_layerRead_le (b : Fin P → SpongePort)
    (read : (i : SpongePort) → HwReg X Z M → Addr X Z i → Resp X Z i) (B : Set (HwReg X Z M))
    [DecidablePred (· ∈ B)] (g : HwReg X Z M → ℕ) (N : ℕ)
    (hg : ∀ p, GrowsBy (fun x : (Addr X Z p × Resp X Z p) × HwReg X Z M ↦ g x.2) 1
      (hwPort (read p)))
    (h2 : ∀ z : Z, z + z = 0)
    (badH : Z → HwReg X Z M → Prop) (hB : ∀ s, s ∈ B ↔ ∃ z, badH z s)
    (hloc : CellLocal (compressReg X Z M) (read .h) badH)
    {εh εk εk' r : ℝ} (hεh : 0 ≤ εh) (hεk : 0 ≤ εk) (hεk' : 0 ≤ εk')
    (hr : εh + 112 * εk + 112 * εk' ≤ r)
    (hsh : ScalarFreshAt (compressReg X Z M) (read .h) (· ∈ B) g (N + P) εh)
    (hsk : ScalarFreshAt (compressReg X Z M) (read .k) (· ∈ B) g (N + P) εk)
    (hsk' : ScalarFreshAt (compressReg X Z M) (read .k') (· ∈ B) g (N + P) εk')
    {wk wk' : HwReg X Z M → Finset X}
    (hwk : PortWitness (compressReg X Z M) (read .k) (· ∈ B) wk) (hmk : ∀ s, (wk s).card ≤ 28)
    (hwk' : PortWitness (compressReg X Z M) (read .k') (· ∈ B) wk')
    (hmk' : ∀ s, (wk' s).card ≤ 28)
    {ρ : Matrix (Round.Lane X Z b × HwReg X Z M) (Round.Lane X Z b × HwReg X Z M) ℂ}
    (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun ω : Round.Lane X Z b × HwReg X Z M ↦ g ω.2) (Set.Iic N) ρ) :
    QuantumRuntime.potential (hwProjector B)
        (MatrixMap.conj (hwPort (layerRead read b)) ρ) ^ (2⁻¹ : ℝ) ≤
      QuantumRuntime.potential (hwProjector B) ρ ^ (2⁻¹ : ℝ) +
        (P * ENNReal.ofReal r * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  have h := rpow_mass_portOp_layerRead_le b compressReg_mul_self conjTranspose_compressReg read
    (· ∈ B) g N hg h2 badH hB hloc hεh hεk hεk' hr hsh hsk hsk' hwk hmk hwk' hmk' hρ hρg
  rw [hwProjector_eq_ind, potential_ind_eq, potential_ind_eq]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg P), ENNReal.ofReal_natCast] at h
  exact h

/-- **The grade growth of the hardwired sublayer**: at most `P`, on any operator. -/
theorem querySupportedOn_hwPort_layerRead (b : Fin P → SpongePort)
    (read : (i : SpongePort) → HwReg X Z M → Addr X Z i → Resp X Z i) (g : HwReg X Z M → ℕ)
    (hg : ∀ p, GrowsBy (fun x : (Addr X Z p × Resp X Z p) × HwReg X Z M ↦ g x.2) 1
      (hwPort (read p)))
    {N : ℕ} {ρ : Matrix (Round.Lane X Z b × HwReg X Z M) (Round.Lane X Z b × HwReg X Z M) ℂ}
    (hρg : QuerySupportedOn (fun ω : Round.Lane X Z b × HwReg X Z M ↦ g ω.2) (Set.Iic N) ρ) :
    QuerySupportedOn (fun ω : Round.Lane X Z b × HwReg X Z M ↦ g ω.2) (Set.Iic (N + P))
      (MatrixMap.conj (hwPort (layerRead read b)) ρ) :=
  querySupportedOn_conj (growsBy_portOp_layerRead b compressReg_mul_self read g hg) hρg

end hardwired

end leanSphincs.QuantumGame.Parallel.Qrpm

end
