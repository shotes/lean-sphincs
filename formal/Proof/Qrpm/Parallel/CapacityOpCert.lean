module

public import Proof.Qrpm.Parallel.Duplicates
public import Proof.Qrpm.Parallel.PortBound

@[expose] public section

/-!
# Port-specific certificates of the hardwired ports

`posSemidef_spongeHardwired_certificate` charges every port with one common fresh rate `ε`. The
mixed transition of §5.1 must not take a maximum of the `h` fraction and the capacity fraction:
the `h` port is charged `6 (2^-160 + price d)`, the `k`, `k'` ports only `6 c(T)`. A port's
certificate only reads that port's fresh fraction, so it holds with the port's own rate from a
`PortBound` (`instability_h_le`, `instability_k_le`, `instability_k'_le`):

* `posSemidef_spongeCompressed_certificate_port`, `posSemidef_spongeHardwired_certificate_port`:
  the commutator Gram bound `[Q, U] P` with rate `6 ε_i` on the grades `≤ n`;
* `scalarFreshAt_port`: the graded scalar good-to-bad estimate `ScalarFreshAt` consumed by the
  mixed layer, for the port `(spongeHardwired X Z W m).U i`, any read with that port;
* `scalarFreshAt_hRead`, `scalarFreshAt_kRead`, `scalarFreshAt_k'Read`: its three instances;
* `growsBy_hRead`, `growsBy_kRead`, `growsBy_k'Read`: every port raises the live grade by at most
  one.
-/

open Matrix OracleSpec
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Parallel _root_.Quantum.Sponge.Short

/-- The rate of port `i`. -/
def spongePortRate (εh εk εk' : ℝ≥0∞) : SpongePort → ℝ≥0∞
  | .h => εh
  | .k => εk
  | .k' => εk'

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z]

/-- **The per-port certificate of the compressed ports with port-specific rates.** -/
theorem posSemidef_spongeCompressed_certificate_port (S : Set (Dbs X Z)) [DecidablePred (· ∈ S)]
    (hup : UpClosed S) {n : ℕ} {εh εk εk' : ℝ≥0∞} (hε : PortBound S (n + 1) εh εk εk')
    (i : SpongePort) (hεtop : spongePortRate εh εk εk' i ≠ ⊤) :
    let U := (spongeCompressed X Z).U i
    let Q := (1 : Matrix (spongeIn X Z i) (spongeIn X Z i) ℂ) ⊗ₖ dbsProjector S
    let P : Matrix (spongeIn X Z i × DbReg X Z) (spongeIn X Z i × DbReg X Z) ℂ :=
      diagonal fun m ↦ if dbGrade m.2 ≤ n then (1 : ℂ) else 0
    ((6 * (spongePortRate εh εk εk' i).toReal) •
        (1 : Matrix (spongeIn X Z i × DbReg X Z) (spongeIn X Z i × DbReg X Z) ℂ) -
      ((Q * U - U * Q) * P)ᴴ * ((Q * U - U * Q) * P)).PosSemidef := by
  have hr0 : 0 ≤ 6 * (spongePortRate εh εk εk' i).toReal := by positivity
  cases i
  · let _ : UniformAnswerMeasure (Z →ₒ X) := UniformAnswerMeasure.ofFiniteNonempty _
    refine posSemidef_port_certificate (splitH (Z × X)) (fun d b ↦ (d, b.1, b.2))
      (fun _ _ _ ↦ rfl) (fun D : DbReg X Z ↦ decide (D.toDbs ∈ S)) dbGrade
      (fun b ↦ b.1.size ≤ n ∧ b.2.size ≤ n) n
      (fun d b ↦ by simp only [dbGrade, max_le_iff]) hr0 fun b hb ↦ ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hεtop
      (instability_h_le hup hε b.1 b.2 hb.1 hb.2)) (by norm_num)
  · let _ : UniformAnswerMeasure (X →ₒ Z) := UniformAnswerMeasure.ofFiniteNonempty _
    refine posSemidef_port_certificate (splitK (X × Z)) (fun d b ↦ (b.1, d, b.2))
      (fun _ _ _ ↦ rfl) (fun D : DbReg X Z ↦ decide (D.toDbs ∈ S)) dbGrade
      (fun b ↦ b.1.size ≤ n ∧ b.2.size ≤ n) n
      (fun d b ↦ by simp only [dbGrade, max_le_iff]; tauto) hr0 fun b hb ↦ ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hεtop
      (instability_k_le hup hε b.1 b.2 hb.1 hb.2)) (by norm_num)
  · let _ : UniformAnswerMeasure (X →ₒ Z) := UniformAnswerMeasure.ofFiniteNonempty _
    refine posSemidef_port_certificate (splitK' (X × Z)) (fun d b ↦ (b.1, b.2, d))
      (fun _ _ _ ↦ rfl) (fun D : DbReg X Z ↦ decide (D.toDbs ∈ S)) dbGrade
      (fun b ↦ b.1.size ≤ n ∧ b.2.size ≤ n) n
      (fun d b ↦ by simp only [dbGrade, max_le_iff]; tauto) hr0 fun b hb ↦ ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hεtop
      (instability_k'_le hup hε b.1 b.2 hb.1 hb.2)) (by norm_num)

variable [Fintype M] [DecidableEq M]

/-- **The per-port certificate of the hardwired ports with port-specific rates**, every slice of
the event upward closed with its port bound. -/
theorem posSemidef_spongeHardwired_certificate_port (S : Set (HwReg X Z M))
    [DecidablePred (· ∈ S)] (hup : ∀ W m, UpClosed (slice S W m)) {n : ℕ} {εh εk εk' : ℝ≥0∞}
    (hε : ∀ W m, PortBound (slice S W m) (n + 1) εh εk εk') (W₀ : Hw X Z) (m₀ : M)
    (i : SpongePort) (hεtop : spongePortRate εh εk εk' i ≠ ⊤) :
    let U := (spongeHardwired X Z W₀ m₀).U i
    let Q := (1 : Matrix (spongeIn X Z i) (spongeIn X Z i) ℂ) ⊗ₖ hwProjector S
    let P : Matrix (spongeIn X Z i × HwReg X Z M) (spongeIn X Z i × HwReg X Z M) ℂ :=
      diagonal fun q ↦ if dbGrade q.2.1 ≤ n then (1 : ℂ) else 0
    ((6 * (spongePortRate εh εk εk' i).toReal) •
        (1 : Matrix (spongeIn X Z i × HwReg X Z M) (spongeIn X Z i × HwReg X Z M) ℂ) -
      ((Q * U - U * Q) * P)ᴴ * ((Q * U - U * Q) * P)).PosSemidef := by
  intro U Q P
  let e := hwSplit X Z M (spongeIn X Z i)
  let Ub : Hw X Z × M →
      Matrix (spongeIn X Z i × DbReg X Z) (spongeIn X Z i × DbReg X Z) ℂ := fun b ↦
    labelProjector (fun q : spongeIn X Z i × DbReg X Z ↦ hwMaskFn b.1 i q.1) false *
        (spongeCompressed X Z).U i +
      hwShift b.1 i ⊗ₖ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ)
  let Qb : Hw X Z × M →
      Matrix (spongeIn X Z i × DbReg X Z) (spongeIn X Z i × DbReg X Z) ℂ := fun b ↦
    (1 : Matrix (spongeIn X Z i) (spongeIn X Z i) ℂ) ⊗ₖ dbsProjector (slice S b.1 b.2)
  let Pb : Hw X Z × M →
      Matrix (spongeIn X Z i × DbReg X Z) (spongeIn X Z i × DbReg X Z) ℂ := fun _ ↦
    diagonal fun q : spongeIn X Z i × DbReg X Z ↦ if dbGrade q.2 ≤ n then (1 : ℂ) else 0
  have hu : U = liftBlocks e Ub := spongeHardwired_U W₀ m₀ i
  have hq : Q = liftBlocks e Qb := one_kronecker_hwProjector_eq_liftBlocks S _
  have hp : P = liftBlocks e Pb := (liftBlocks_diagonal e _).symm
  have hb (b : Hw X Z × M) :
      ((6 * (spongePortRate εh εk εk' i).toReal) •
          (1 : Matrix (spongeIn X Z i × DbReg X Z) (spongeIn X Z i × DbReg X Z) ℂ) -
        (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ * (((Qb * Ub - Ub * Qb) * Pb) b)).PosSemidef := by
    have hQL : Qb b * labelProjector (fun q : spongeIn X Z i × DbReg X Z ↦ hwMaskFn b.1 i q.1)
        false = labelProjector (fun q : spongeIn X Z i × DbReg X Z ↦ hwMaskFn b.1 i q.1) false *
          Qb b := by
      simp only [Qb, dbsProjector, one_kronecker_labelProjector]
      exact labelProjector_mul_comm _ _ _ _
    have hQN : Qb b * (hwShift b.1 i ⊗ₖ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ)) =
        (hwShift b.1 i ⊗ₖ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ)) * Qb b := by
      simp only [Qb, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact posSemidef_masked_certificate (fun q : spongeIn X Z i × DbReg X Z ↦ hwMaskFn b.1 i q.1)
      ((spongeCompressed X Z).U i) _ (Qb b) (Pb b) hQL hQN
      (posSemidef_spongeCompressed_certificate_port (slice S b.1 b.2) (hup b.1 b.2)
        (hε b.1 b.2) i hεtop)
  have hh := posSemidef_liftBlocks e hb
  change (liftBlocks e ((6 * (spongePortRate εh εk εk' i).toReal) • 1 -
    (fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) * ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_sub, liftBlocks_smul, liftBlocks_one] at hh
  change (_ - liftBlocks e ((fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) *
    ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_mul, liftBlocks_adjoint, liftBlocks_mul, liftBlocks_sub, liftBlocks_mul,
    liftBlocks_mul, ← hq, ← hp, ← hu] at hh
  exact hh

/-! ## The graded scalar estimate -/

/-- The identity next to the event projector is the indicator of the event on the register. -/
theorem one_kronecker_hwProjector_eq_ind {A : Type} [Fintype A] [DecidableEq A]
    (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] :
    (1 : Matrix A A ℂ) ⊗ₖ hwProjector S = ind fun x : A × HwReg X Z M ↦ x.2 ∈ S := by
  rw [hwProjector, one_kronecker_labelProjector]
  ext x' x
  by_cases he : x' = x
  · subst he
    by_cases hs : x'.2 ∈ S <;> simp [labelProjector, ind_apply, hs]
  · simp [labelProjector, ind_apply, he]

/-- **A commutator certificate gives the graded scalar fresh estimate** of a port. -/
theorem scalarFreshAt_of_certificate {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (read : HwReg X Z M → A → Y) (S : Set (HwReg X Z M))
    [DecidablePred (· ∈ S)] {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hcert : let U := portOp (compressReg X Z M) read
      let Q := (1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ hwProjector S
      let P : Matrix ((A × Y) × HwReg X Z M) ((A × Y) × HwReg X Z M) ℂ :=
        diagonal fun q ↦ if dbGrade q.2.1 ≤ n then (1 : ℂ) else 0
      (r • (1 : Matrix ((A × Y) × HwReg X Z M) ((A × Y) × HwReg X Z M) ℂ) -
        ((Q * U - U * Q) * P)ᴴ * ((Q * U - U * Q) * P)).PosSemidef) :
    ScalarFreshAt (compressReg X Z M) read (· ∈ S) (fun s ↦ dbGrade s.1) n r := by
  intro σ hσ hB hsupp
  set U := portOp (compressReg X Z M) read
  set Q := (1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ hwProjector S with hQdef
  have hQ : Q = ind fun x : (A × Y) × HwReg X Z M ↦ x.2 ∈ S :=
    one_kronecker_hwProjector_eq_ind S
  have hQσ : Q * σ = 0 := by rw [hQ]; exact hB
  have hc : MatrixMap.conj Q (MatrixMap.conj U σ) = MatrixMap.conj (Q * U - U * Q) σ := by
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul]
    refine conj_eq_of_mul_eq hσ.1 ?_
    rw [Matrix.sub_mul, Matrix.mul_assoc U, hQσ, Matrix.mul_zero, sub_zero]
  have h := ofReal_trace_conj_le_of_certificate (Q * U - U * Q) _ hr hcert hσ
    (hsupp.conj_diagonal_eq_self fun q hq ↦ by simp [Set.mem_Iic.mp hq])
  rw [← hc, ← ENNReal.ofReal_mul hr] at h
  have htr : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  rw [show (ind fun x : (A × Y) × HwReg X Z M ↦ x.2 ∈ S) = Q from hQ.symm, hQ,
    trace_ind_mul_eq_conj, ← hQ]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr htr)).mp h

/-- **The graded scalar fresh estimate of the `h` port with its own rate.** -/
theorem scalarFreshAt_hRead (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (hup : ∀ W m, UpClosed (slice S W m)) {n : ℕ} {εh εk εk' : ℝ≥0∞}
    (hε : ∀ W m, PortBound (slice S W m) (n + 1) εh εk εk') (hεtop : εh ≠ ⊤) :
    ScalarFreshAt (compressReg X Z M) hRead (· ∈ S) (fun s ↦ dbGrade s.1) n
      (6 * εh.toReal) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · intro σ _ _ _
    have : σ = 0 := by ext x; exact (IsEmpty.false x.2.2.2).elim
    simp [this]
  exact scalarFreshAt_of_certificate _ S (by positivity)
    (posSemidef_spongeHardwired_certificate_port S hup hε (Database.empty, Database.empty,
      Database.empty) m₀ .h hεtop)

/-- **The graded scalar fresh estimate of the `k` port with its own rate.** -/
theorem scalarFreshAt_kRead (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (hup : ∀ W m, UpClosed (slice S W m)) {n : ℕ} {εh εk εk' : ℝ≥0∞}
    (hε : ∀ W m, PortBound (slice S W m) (n + 1) εh εk εk') (hεtop : εk ≠ ⊤) :
    ScalarFreshAt (compressReg X Z M) kRead (· ∈ S) (fun s ↦ dbGrade s.1) n
      (6 * εk.toReal) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · intro σ _ _ _
    have : σ = 0 := by ext x; exact (IsEmpty.false x.2.2.2).elim
    simp [this]
  exact scalarFreshAt_of_certificate _ S (by positivity)
    (posSemidef_spongeHardwired_certificate_port S hup hε (Database.empty, Database.empty,
      Database.empty) m₀ .k hεtop)

/-- **The graded scalar fresh estimate of the `k'` port with its own rate.** -/
theorem scalarFreshAt_k'Read (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (hup : ∀ W m, UpClosed (slice S W m)) {n : ℕ} {εh εk εk' : ℝ≥0∞}
    (hε : ∀ W m, PortBound (slice S W m) (n + 1) εh εk εk') (hεtop : εk' ≠ ⊤) :
    ScalarFreshAt (compressReg X Z M) k'Read (· ∈ S) (fun s ↦ dbGrade s.1) n
      (6 * εk'.toReal) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · intro σ _ _ _
    have : σ = 0 := by ext x; exact (IsEmpty.false x.2.2.2).elim
    simp [this]
  exact scalarFreshAt_of_certificate _ S (by positivity)
    (posSemidef_spongeHardwired_certificate_port S hup hε (Database.empty, Database.empty,
      Database.empty) m₀ .k' hεtop)

/-! ## Grades -/

/-- A cell change raises the grade by at most one. -/
theorem dbGrade_le_of_eraseCell_eq (i : SpongePort) (a : spongeIn X Z i) {D D' : DbReg X Z}
    (h : eraseCell i a D' = eraseCell i a D) : dbGrade D' ≤ dbGrade D + 1 := by
  obtain ⟨dh, dk, dk'⟩ := D
  obtain ⟨dh₂, dk₂, dk₂'⟩ := D'
  cases i <;> simp only [eraseCell, Prod.mk.injEq] at h <;> obtain ⟨h1, h2, h3⟩ := h
  · have hs := size_le_of_eq_off (a := (a : Z × X).1) (D := dh) (D' := dh₂) fun x hx ↦ by
      simpa [Function.update_of_ne hx] using congrFun h1 x
    subst h2 h3
    simp only [dbGrade]
    omega
  · have hs := size_le_of_eq_off (a := (a : X × Z).1) (D := dk) (D' := dk₂) fun x hx ↦ by
      simpa [Function.update_of_ne hx] using congrFun h2 x
    subst h1 h3
    simp only [dbGrade]
    omega
  · have hs := size_le_of_eq_off (a := (a : X × Z).1) (D := dk') (D' := dk₂') fun x hx ↦ by
      simpa [Function.update_of_ne hx] using congrFun h3 x
    subst h1 h2
    simp only [dbGrade]
    omega

/-- **The `h` port raises the live grade by at most one.** -/
theorem growsBy_hRead :
    GrowsBy (fun x : (Z × X) × HwReg X Z M ↦ dbGrade x.2.1) 1
      (portOp (compressReg X Z M) hRead) := by
  intro ω' ω h
  have h' : (spongeHardwired X Z ω.2.2.1 ω.2.2.2).U .h ω' ω ≠ 0 := h
  obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero _ _ .h ω.1 ω'.1 ω.2 ω'.2 h'
  exact dbGrade_le_of_eraseCell_eq .h ω.1 hD

/-- **The `k` port raises the live grade by at most one.** -/
theorem growsBy_kRead :
    GrowsBy (fun x : (X × Z) × HwReg X Z M ↦ dbGrade x.2.1) 1
      (portOp (compressReg X Z M) kRead) := by
  intro ω' ω h
  have h' : (spongeHardwired X Z ω.2.2.1 ω.2.2.2).U .k ω' ω ≠ 0 := h
  obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero _ _ .k ω.1 ω'.1 ω.2 ω'.2 h'
  exact dbGrade_le_of_eraseCell_eq .k ω.1 hD

/-- **The `k'` port raises the live grade by at most one.** -/
theorem growsBy_k'Read :
    GrowsBy (fun x : (X × Z) × HwReg X Z M ↦ dbGrade x.2.1) 1
      (portOp (compressReg X Z M) k'Read) := by
  intro ω' ω h
  have h' : (spongeHardwired X Z ω.2.2.1 ω.2.2.2).U .k' ω' ω ≠ 0 := h
  obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero _ _ .k' ω.1 ω'.1 ω.2 ω'.2 h'
  exact dbGrade_le_of_eraseCell_eq .k' ω.1 hD

end leanSphincs.QuantumGame.Parallel.Qrpm

end
