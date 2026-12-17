module

public import Proof.Qrpm.Assembly.TrialScan
public import Proof.Qrom.Assembly.TrialKeep

@[expose] public section

/-!
# A read of a decompressed-fixed cell is a classical memory update

For the record runtime `runtimeR m₀`, a read port of `h`, `k` or `k'` at a cell whose decompressed
content (hardwired value, else database value: `cH`, `cK`, `cK'`) is fixed to `v` on the support:

* every outcome other than `some v` has the zero branch, and the decompressed databases and the
  hardwired cells (with all their entanglement) stay, the content of the read cell is the outcome
  (`dsupp_readH`, `dsupp_readK`, `dsupp_readK'`);
* **the outcome `(some v, m)` is exactly the classical update of the memory**: the post-state is
  the input conjugated by `memKraus m m'` (`qpost_classical`, from `readKrausH_fix`, …);
* hence for every diagonal event `Bad` that ignores the memory (`MemBlind`) the outcome
  `(some v, m)` carries exactly the mass of `Bad` with memory `m` (`diag_qpost_fix`), and the
  outcomes together carry exactly the mass of `Bad` (`sum_diag_readH`, …): no resampling, no change
  of any memory-blind potential.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (dec DSupp Supp DbFree dsupp_zero
  eq_zero_of_dsupp_empty dsupp_frame qso_dec_queryStep ecut_eq_iff)
open scoped Kronecker ENNReal

/-! ## Contents and memory-blind events -/

section defs

variable {X Z N : Type}

/-- The decompressed content of cell `z` of `h`. -/
def cH (z : Z) (s : HwReg X Z N) : Option X := (s.2.1.1 z).or (s.1.1 z)

/-- The decompressed content of cell `x` of `k`. -/
def cK (x : X) (s : HwReg X Z N) : Option Z := (s.2.1.2.1 x).or (s.1.2.1 x)

/-- The decompressed content of cell `x` of `k'`. -/
def cK' (x : X) (s : HwReg X Z N) : Option Z := (s.2.1.2.2 x).or (s.1.2.2 x)

/-- An event that ignores the memory. -/
def MemBlind (Bad : Set (HwReg X Z N)) : Prop :=
  ∀ s s' : HwReg X Z N, s.1 = s'.1 → s.2.1 = s'.2.1 → (s ∈ Bad ↔ s' ∈ Bad)

theorem dbFree_cH (z : Z) (P : Option X → Prop) : DbFree {s : HwReg X Z N | P (cH z s)} :=
  fun s s' hs h1 h2 ↦ by change P ((s'.2.1.1 z).or (s'.1.1 z)); rw [h1, h2]; exact hs

theorem dbFree_cK (x : X) (P : Option Z → Prop) : DbFree {s : HwReg X Z N | P (cK x s)} :=
  fun s s' hs h1 h2 ↦ by change P ((s'.2.1.2.1 x).or (s'.1.2.1 x)); rw [h1, h2]; exact hs

theorem dbFree_cK' (x : X) (P : Option Z → Prop) : DbFree {s : HwReg X Z N | P (cK' x s)} :=
  fun s s' hs h1 h2 ↦ by change P ((s'.2.1.2.2 x).or (s'.1.2.2 x)); rw [h1, h2]; exact hs

end defs

/-! ## Decompressed classical Kraus operators -/

section core

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {N : Type} [Fintype N] [DecidableEq N]

/-- The classical memory update `m ↦ m'` (accepting memory `m`), the identity elsewhere. -/
noncomputable def memKraus (m m' : N) : Matrix (Unit × HwReg X Z N) (Unit × HwReg X Z N) ℂ :=
  (1 : Matrix Unit Unit ℂ) ⊗ₖ clsKraus (fun b : Hw X Z × N ↦ b.2 = m) (fun b ↦ (b.1, m'))
    (fun _ ↦ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ))

theorem compress_clsKraus (p : Hw X Z × N → Prop) [DecidablePred p] (φ : Hw X Z × N → Hw X Z × N)
    (R : Hw X Z × N → Matrix (DbReg X Z) (DbReg X Z) ℂ) :
    compressReg X Z N * clsKraus p φ R * compressReg X Z N =
      clsKraus p φ fun b ↦ compressDbs X Z * R b * compressDbs X Z := by
  rw [compressReg, kron_one_mul_clsKraus_dec, clsKraus_mul_kron_one_dec]

theorem compress_clsKraus_one (p : Hw X Z × N → Prop) [DecidablePred p]
    (φ : Hw X Z × N → Hw X Z × N) :
    compressReg X Z N * clsKraus p φ (fun _ ↦ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ)) =
      clsKraus p φ (fun _ ↦ 1) * compressReg X Z N := by
  have h := compress_clsKraus p φ (fun _ ↦ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ))
  simp only [Matrix.mul_one, compressDbs_mul_self] at h
  calc _ = compressReg X Z N * clsKraus p φ (fun _ ↦ 1) * compressReg X Z N *
        compressReg X Z N := by rw [Matrix.mul_assoc _ (compressReg X Z N), compressReg_mul_self,
          Matrix.mul_one]
    _ = _ := by rw [h]

theorem clsKraus_diag_mul (p : Hw X Z × N → Prop) [DecidablePred p] (φ : Hw X Z × N → Hw X Z × N)
    (g g' : Hw X Z × N → DbReg X Z → Prop) [∀ b D, Decidable (g b D)] [∀ b D, Decidable (g' b D)] :
    clsKraus p φ (fun b ↦ diagonal fun D ↦ if g' b D then (1 : ℂ) else 0) *
        diagonal (fun s : HwReg X Z N ↦ if g s.2 s.1 then (1 : ℂ) else 0) =
      clsKraus p φ (fun b ↦ diagonal fun D ↦ if g' b D ∧ g b D then (1 : ℂ) else 0) := by
  ext s' s
  rw [mul_diagonal, clsKraus_apply, clsKraus_apply]
  split_ifs <;> simp_all [diagonal_apply]

theorem clsKraus_one_mul_diag (p : Hw X Z × N → Prop) [DecidablePred p]
    (φ : Hw X Z × N → Hw X Z × N) (g : Hw X Z × N → DbReg X Z → Prop) [∀ b D, Decidable (g b D)] :
    clsKraus p φ (fun _ ↦ (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ)) *
        diagonal (fun s : HwReg X Z N ↦ if g s.2 s.1 then (1 : ℂ) else 0) =
      clsKraus p φ (fun b ↦ diagonal fun D ↦ if g b D then (1 : ℂ) else 0) := by
  ext s' s
  rw [mul_diagonal, clsKraus_apply, clsKraus_apply]
  split_ifs <;> simp_all [diagonal_apply, Matrix.one_apply]

variable (p : Hw X Z × N → Prop) [DecidablePred p] (φ : Hw X Z × N → Hw X Z × N)
  (R : Hw X Z × N → Matrix (DbReg X Z) (DbReg X Z) ℂ) (g g' : Hw X Z × N → DbReg X Z → Prop)
  [∀ b D, Decidable (g b D)] [∀ b D, Decidable (g' b D)]
  (hR : ∀ b, compressDbs X Z * R b * compressDbs X Z = diagonal fun D ↦ if g' b D then 1 else 0)

include hR in
theorem clsKraus_mul_hwDecProj_eq :
    clsKraus p φ R * hwDecProj {s : HwReg X Z N | g s.2 s.1} =
      compressReg X Z N * clsKraus p φ (fun b ↦ diagonal fun D ↦ if g' b D ∧ g b D then 1 else 0) *
        compressReg X Z N := by
  have hC := compressReg_mul_self (X := X) (Z := Z) (M := N)
  have hK : clsKraus p φ R = compressReg X Z N *
      clsKraus p φ (fun b ↦ diagonal fun D ↦ if g' b D then (1 : ℂ) else 0) * compressReg X Z N := by
    rw [← funext hR, ← compress_clsKraus, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC,
      Matrix.one_mul, Matrix.mul_assoc, hC, Matrix.mul_one]
  rw [hK, hwDecProj]
  have hd : (diagonal fun s : HwReg X Z N ↦ if s ∈ {s : HwReg X Z N | g s.2 s.1} then (1 : ℂ) else 0) =
      diagonal fun s ↦ if g s.2 s.1 then 1 else 0 := rfl
  rw [hd, ← clsKraus_diag_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (compressReg X Z N) (compressReg X Z N), hC, Matrix.one_mul]

include hR in
/-- **On the fixed support, a decompressed-diagonal classical Kraus operator is its memory part.** -/
theorem clsKraus_fix (hg : ∀ b D, g b D → g' b D) :
    clsKraus p φ R * hwDecProj {s : HwReg X Z N | g s.2 s.1} =
      clsKraus p φ (fun _ ↦ 1) * hwDecProj {s : HwReg X Z N | g s.2 s.1} := by
  have hC := compressReg_mul_self (X := X) (Z := Z) (M := N)
  rw [clsKraus_mul_hwDecProj_eq p φ R g g' hR]
  have he : (fun b ↦ diagonal fun D ↦ if g' b D ∧ g b D then (1 : ℂ) else 0) =
      fun b ↦ diagonal fun D ↦ if g b D then (1 : ℂ) else 0 := by
    funext b
    congr 1
    funext D
    by_cases h : g b D
    · simp [h, hg b D h]
    · simp [h]
  rw [he, ← clsKraus_one_mul_diag, hwDecProj, ← Matrix.mul_assoc, compress_clsKraus_one]
  simp only [Matrix.mul_assoc]
  rfl

include hR in
/-- On the fixed support, a decompressed-diagonal classical Kraus operator of a disjoint outcome
vanishes. -/
theorem clsKraus_fix_zero (hg : ∀ b D, g b D → ¬ g' b D) :
    clsKraus p φ R * hwDecProj {s : HwReg X Z N | g s.2 s.1} = 0 := by
  rw [clsKraus_mul_hwDecProj_eq p φ R g g' hR]
  have he : (fun b ↦ diagonal fun D ↦ if g' b D ∧ g b D then (1 : ℂ) else 0) = fun _ ↦ 0 := by
    funext b
    ext D D'
    rw [diagonal_apply, Matrix.zero_apply]
    split_ifs with hD hc
    · exact absurd hc.1 (hg b D hc.2)
    · rfl
    · rfl
  rw [he, clsKraus_eq_zero (fun _ _ ↦ rfl), Matrix.mul_zero, Matrix.zero_mul]

end core

/-! ## The three reads -/

section reads

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {N : Type} [Fintype N] [DecidableEq N]

theorem dec_readH (w : Database Z X) (z : Z) (o : Option X) :
    compressDbs X Z * (cellRead w z o ⊗ₖ
      (1 : Matrix (Database X Z × Database X Z) (Database X Z × Database X Z) ℂ)) *
        compressDbs X Z = diagonal fun D : DbReg X Z ↦ if (w z).or (D.1 z) = o then 1 else 0 := by
  rw [← one_kronecker_one, compressDbs]
  simp only [← mul_kronecker_mul, Matrix.mul_one, compressAll_mul_self,
    compressAll_mul_cellRead_mul_compressAll_dec]
  simp only [← diagonal_one, diagonal_kronecker_diagonal, mul_one]

theorem dec_readK (w : Database X Z) (x : X) (o : Option Z) :
    compressDbs X Z * ((1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ (cellRead w x o ⊗ₖ
      (1 : Matrix (Database X Z) (Database X Z) ℂ))) * compressDbs X Z =
        diagonal fun D : DbReg X Z ↦ if (w x).or (D.2.1 x) = o then 1 else 0 := by
  rw [compressDbs]
  simp only [← mul_kronecker_mul, Matrix.mul_one, compressAll_mul_self,
    compressAll_mul_cellRead_mul_compressAll_dec]
  simp only [← diagonal_one, diagonal_kronecker_diagonal, one_mul, mul_one]

theorem dec_readK' (w : Database X Z) (x : X) (o : Option Z) :
    compressDbs X Z * ((1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ
      ((1 : Matrix (Database X Z) (Database X Z) ℂ) ⊗ₖ cellRead w x o)) * compressDbs X Z =
        diagonal fun D : DbReg X Z ↦ if (w x).or (D.2.2 x) = o then 1 else 0 := by
  rw [compressDbs]
  simp only [← mul_kronecker_mul, Matrix.mul_one, compressAll_mul_self,
    compressAll_mul_cellRead_mul_compressAll_dec]
  simp only [← diagonal_one, diagonal_kronecker_diagonal, one_mul]

variable (m : N)

theorem readKrausH_fix (z : Z) (u : N → Option X → N) (v : X) :
    hwReadKraus (.readH z u) (some v, m) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cH z s = some v}) =
      memKraus m (u m (some v)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cH z s = some v}) := by
  have h := clsKraus_fix (X := X) (Z := Z) (N := N) (fun b : Hw X Z × N ↦ b.2 = m)
    (fun b ↦ (b.1, u m (some v))) (fun b ↦ cellRead b.1.1 z (some v) ⊗ₖ
      (1 : Matrix (Database X Z × Database X Z) (Database X Z × Database X Z) ℂ))
    (fun b D ↦ (b.1.1 z).or (D.1 z) = some v) (fun b D ↦ (b.1.1 z).or (D.1 z) = some v)
    (fun b ↦ dec_readH b.1.1 z (some v)) (fun _ _ h ↦ h)
  change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausH z u (some v, m)) * _ = _
  rw [memKraus, ← mul_kronecker_mul, ← mul_kronecker_mul]
  exact congrArg (fun K ↦ ((1 : Matrix Unit Unit ℂ) * 1) ⊗ₖ K) h

theorem readKrausH_zero (z : Z) (u : N → Option X → N) (v : X) {o : Option X} (ho : o ≠ some v) :
    hwReadKraus (.readH z u) (o, m) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cH z s = some v}) = 0 := by
  have h := clsKraus_fix_zero (X := X) (Z := Z) (N := N) (fun b : Hw X Z × N ↦ b.2 = m)
    (fun b ↦ (b.1, u m o)) (fun b ↦ cellRead b.1.1 z o ⊗ₖ
      (1 : Matrix (Database X Z × Database X Z) (Database X Z × Database X Z) ℂ))
    (fun b D ↦ (b.1.1 z).or (D.1 z) = some v) (fun b D ↦ (b.1.1 z).or (D.1 z) = o)
    (fun b ↦ dec_readH b.1.1 z o) (fun _ _ h h' ↦ ho (h'.symm.trans h))
  change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausH z u (o, m)) * _ = _
  rw [← mul_kronecker_mul]
  exact (congrArg (fun K ↦ ((1 : Matrix Unit Unit ℂ) * 1) ⊗ₖ K) h).trans (kronecker_zero _)

theorem readKrausK_fix (x : X) (u : N → Option Z → N) (v : Z) :
    hwReadKraus (.readK x u) (some v, m) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cK x s = some v}) =
      memKraus m (u m (some v)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cK x s = some v}) := by
  have h := clsKraus_fix (X := X) (Z := Z) (N := N) (fun b : Hw X Z × N ↦ b.2 = m)
    (fun b ↦ (b.1, u m (some v))) (fun b ↦ (1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ
      (cellRead b.1.2.1 x (some v) ⊗ₖ (1 : Matrix (Database X Z) (Database X Z) ℂ)))
    (fun b D ↦ (b.1.2.1 x).or (D.2.1 x) = some v) (fun b D ↦ (b.1.2.1 x).or (D.2.1 x) = some v)
    (fun b ↦ dec_readK b.1.2.1 x (some v)) (fun _ _ h ↦ h)
  change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK x u (some v, m)) * _ = _
  rw [memKraus, ← mul_kronecker_mul, ← mul_kronecker_mul]
  exact congrArg (fun K ↦ ((1 : Matrix Unit Unit ℂ) * 1) ⊗ₖ K) h

theorem readKrausK_zero (x : X) (u : N → Option Z → N) (v : Z) {o : Option Z} (ho : o ≠ some v) :
    hwReadKraus (.readK x u) (o, m) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cK x s = some v}) = 0 := by
  have h := clsKraus_fix_zero (X := X) (Z := Z) (N := N) (fun b : Hw X Z × N ↦ b.2 = m)
    (fun b ↦ (b.1, u m o)) (fun b ↦ (1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ
      (cellRead b.1.2.1 x o ⊗ₖ (1 : Matrix (Database X Z) (Database X Z) ℂ)))
    (fun b D ↦ (b.1.2.1 x).or (D.2.1 x) = some v) (fun b D ↦ (b.1.2.1 x).or (D.2.1 x) = o)
    (fun b ↦ dec_readK b.1.2.1 x o) (fun _ _ h h' ↦ ho (h'.symm.trans h))
  change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK x u (o, m)) * _ = _
  rw [← mul_kronecker_mul]
  exact (congrArg (fun K ↦ ((1 : Matrix Unit Unit ℂ) * 1) ⊗ₖ K) h).trans (kronecker_zero _)

theorem readKrausK'_fix (x : X) (u : N → Option Z → N) (v : Z) :
    hwReadKraus (.readK' x u) (some v, m) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cK' x s = some v}) =
      memKraus m (u m (some v)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cK' x s = some v}) := by
  have h := clsKraus_fix (X := X) (Z := Z) (N := N) (fun b : Hw X Z × N ↦ b.2 = m)
    (fun b ↦ (b.1, u m (some v))) (fun b ↦ (1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ
      ((1 : Matrix (Database X Z) (Database X Z) ℂ) ⊗ₖ cellRead b.1.2.2 x (some v)))
    (fun b D ↦ (b.1.2.2 x).or (D.2.2 x) = some v) (fun b D ↦ (b.1.2.2 x).or (D.2.2 x) = some v)
    (fun b ↦ dec_readK' b.1.2.2 x (some v)) (fun _ _ h ↦ h)
  change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK' x u (some v, m)) * _ = _
  rw [memKraus, ← mul_kronecker_mul, ← mul_kronecker_mul]
  exact congrArg (fun K ↦ ((1 : Matrix Unit Unit ℂ) * 1) ⊗ₖ K) h

theorem readKrausK'_zero (x : X) (u : N → Option Z → N) (v : Z) {o : Option Z} (ho : o ≠ some v) :
    hwReadKraus (.readK' x u) (o, m) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwDecProj {s : HwReg X Z N | cK' x s = some v}) = 0 := by
  have h := clsKraus_fix_zero (X := X) (Z := Z) (N := N) (fun b : Hw X Z × N ↦ b.2 = m)
    (fun b ↦ (b.1, u m o)) (fun b ↦ (1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ
      ((1 : Matrix (Database X Z) (Database X Z) ℂ) ⊗ₖ cellRead b.1.2.2 x o))
    (fun b D ↦ (b.1.2.2 x).or (D.2.2 x) = some v) (fun b D ↦ (b.1.2.2 x).or (D.2.2 x) = o)
    (fun b ↦ dec_readK' b.1.2.2 x o) (fun _ _ h h' ↦ ho (h'.symm.trans h))
  change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK' x u (o, m)) * _ = _
  rw [← mul_kronecker_mul]
  exact (congrArg (fun K ↦ ((1 : Matrix Unit Unit ℂ) * 1) ⊗ₖ K) h).trans (kronecker_zero _)

end reads

end leanSphincs.QuantumGame.Qrpm.Trial
