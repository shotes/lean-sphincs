module

public import Proof.Qrpm.Multi.Curve

@[expose] public section

/-!
# Counts and profile constants of the multi-user QRPM ledger

Scalar arithmetic only; nothing here is a statement about a game. `u = 2^-160`, `L = limit p`,
`s = p.limit`, `t = attempts p n B = min B (n 2^27)`, `J = 2^19`.

* `reads p n B = 3 (t (L + 3 J) + 920) = Kp`: the classical reads of every honest signing attempt,
  rejected trials and repeats included, and of the one judge.
* The count majorants of the joint index sets: `roundBound n = n 2^64` structural rows (`R`),
  `trialBound n = n 2^50` static trials (`Nₜ`), `labelBound n = n 2^480` digest labels (`D`),
  `edgeBound n = n 2^184` SHAKE sources (`M`), `requestBound n = n 2^320` PRF requests
  (`Y`), `singleBound n = n 2^221` one-block candidate labels (`S`).
* Profile bounds, for `0 < n`: `attempts_le` (`t ≤ n 2^27`), `attempts_mul_limit_le`
  (`t L ≤ n 2^47`), `reads_le` (`Kp ≤ n 2^50`), `reads_mul_limit_le` (`Kp L ≤ n 2^70`).
* `certPrice_le`: below `2^40` keys, every certified price, the zero-attempt branch included, is
  at most `2^-140`; `portRateAt_le`: then `ρ = √(6 (u + d + 2^-168)) ≤ 2^-68` and `entry_le`:
  `4096 ρ ≤ 2^-56`.
* `fSign p = L (5 · 2^-88 + 2 · 2^-176)`, the per-attempt amplitude fee;
  when `B ≤ n s`, `attempts_mul_fSign_le_six`: `t fSign ≤ n · 6 · 2^-51`.
* Root helpers: `root_mul`, `one_le_root`, `natCast_le_root` (`n ≤ √n 2^20` below `2^40`),
  `sq_le_users` (a square of a count `R ≤ n 2^a` is at most `n 2^(40 + 2 a)`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

/-- `Kp = 3 (t (L + 3 J) + 920)`. -/
def reads (p : Profile) (n B : ℕ) : ℕ := 3 * readCount p n B

/-- `R = n 2^64`: structural rows `Fin n × Round`. -/
def roundBound (n : ℕ) : ℕ := n * 2 ^ 64

/-- `Nₜ = n 2^50`: static trials `(i, key, counter)`, `2^31 · 2^19` per user. -/
def trialBound (n : ℕ) : ℕ := n * 2 ^ 50

/-- `D = n 2^480`: digest labels `Fin n × Req × Base`, `2^(320 + 160)` per user. -/
def labelBound (n : ℕ) : ℕ := n * 2 ^ 480

/-- `M = n 2^184`: SHAKE sources `Fin n × Edge`. -/
def edgeBound (n : ℕ) : ℕ := n * 2 ^ 184

/-- `Y = n 2^320`: PRF requests `Fin n × Req`. -/
def requestBound (n : ℕ) : ℕ := n * 2 ^ 320

/-- `S = n 2^221`: one-block candidate labels `Fin n × (Position × Digest)`, `2^61 · 2^160` per
user. -/
def singleBound (n : ℕ) : ℕ := n * 2 ^ 221

/-! ## Profile bounds -/

theorem limit_le (p : Profile) : limit p ≤ 2 ^ 20 := by
  cases p <;> decide

theorem one_le_limit (p : Profile) : 1 ≤ limit p := by
  cases p <;> decide

theorem attempts_le (p : Profile) (n B : ℕ) : attempts p n B ≤ n * 2 ^ 27 :=
  min_le_right _ _

theorem attempts_mul_limit_le (p : Profile) (n B : ℕ) : attempts p n B * limit p ≤ n * 2 ^ 47 :=
  calc attempts p n B * limit p ≤ n * 2 ^ 27 * 2 ^ 20 :=
        Nat.mul_le_mul (attempts_le p n B) (limit_le p)
    _ = _ := by rw [Nat.mul_assoc, ← pow_add]

theorem reads_le (p : Profile) {n : ℕ} (B : ℕ) (hn : 0 < n) : reads p n B ≤ n * 2 ^ 50 := by
  have ht := attempts_le p n B
  unfold reads readCount
  calc 3 * (attempts p n B * (limit p + 3 * 2 ^ 19) + 920) ≤
        3 * (n * 2 ^ 27 * (limit p + 3 * 2 ^ 19) + 920 * n) := by
        gcongr
        omega
    _ = n * (3 * (2 ^ 27 * (limit p + 3 * 2 ^ 19) + 920)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left n (by cases p <;> decide)

theorem reads_mul_limit_le (p : Profile) {n : ℕ} (B : ℕ) (hn : 0 < n) :
    reads p n B * limit p ≤ n * 2 ^ 70 :=
  calc reads p n B * limit p ≤ n * 2 ^ 50 * 2 ^ 20 :=
        Nat.mul_le_mul (reads_le p B hn) (limit_le p)
    _ = _ := by rw [Nat.mul_assoc, ← pow_add]

theorem reads_mono (p : Profile) {n n' B B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    reads p n B ≤ reads p n' B' :=
  Nat.mul_le_mul_left 3 (readCount_mono p hn hB)

/-! ## Square roots -/

theorem root_mul (a b : ℝ≥0∞) : (a * b) ^ (2⁻¹ : ℝ) = a ^ (2⁻¹ : ℝ) * b ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem one_le_root {n : ℕ} (h : 0 < n) : 1 ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) :=
  ENNReal.one_le_rpow (by exact_mod_cast h) (by norm_num)

theorem root_le_pow {n : ℕ} (hn : n ≤ 2 ^ 40) : (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 2 ^ 20 :=
  root_le_of_le_sq (by rw [← pow_mul]; exact_mod_cast hn)

/-- Below `2^40` keys, `n ≤ √n 2^20`. -/
theorem natCast_le_root {n : ℕ} (hn : n ≤ 2 ^ 40) : (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * 2 ^ 20 :=
  calc (n : ℝ≥0∞) = (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
        rw [← sq, Grades.sq_rpow_inv_two]
    _ ≤ _ := by gcongr; exact root_le_pow hn

/-- `√(n c) ≤ √n · r` from `c ≤ r²`. -/
theorem root_users_le {n : ℕ} {c r : ℝ≥0∞} (h : c ≤ r ^ 2) :
    ((n : ℝ≥0∞) * c) ^ (2⁻¹ : ℝ) ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * r := by
  rw [root_mul]
  gcongr
  exact root_le_of_le_sq h

/-- A count `R ≤ n 2^a` with `n ≤ 2^40` has `R² ≤ n 2^(40 + 2 a)`. -/
theorem sq_le_users {R n a : ℕ} (hR : R ≤ n * 2 ^ a) (hn : n ≤ 2 ^ 40) :
    R ^ 2 ≤ n * 2 ^ (40 + 2 * a) :=
  calc R ^ 2 ≤ (n * 2 ^ a) ^ 2 := Nat.pow_le_pow_left hR 2
    _ = n * (n * 2 ^ (2 * a)) := by rw [pow_mul']; ring
    _ ≤ n * (2 ^ 40 * 2 ^ (2 * a)) := by gcongr
    _ = n * 2 ^ (40 + 2 * a) := by rw [pow_add]

/-- The cast of a count bound. -/
theorem cast_le_users {R n a : ℕ} (hR : R ≤ n * 2 ^ a) : (R : ℝ≥0∞) ≤ n * 2 ^ a := by
  exact_mod_cast hR

/-- The cast of the square bound. -/
theorem cast_sq_le_users {R n a : ℕ} (hR : R ≤ n * 2 ^ a) (hn : n ≤ 2 ^ 40) :
    (R : ℝ≥0∞) ^ 2 ≤ n * 2 ^ (40 + 2 * a) := by
  exact_mod_cast sq_le_users hR hn

/-- A count `R ≤ n 2^a` with `n ≤ 2^40` is at most `2^(40 + a)`. -/
theorem cast_le_abs {R n a : ℕ} (hR : R ≤ n * 2 ^ a) (hn : n ≤ 2 ^ 40) :
    (R : ℝ≥0∞) ≤ 2 ^ (40 + a) := by
  have : R ≤ 2 ^ (40 + a) := hR.trans (by rw [pow_add]; gcongr)
  exact_mod_cast this

/-- `2^a 2^-(a + c) = 2^-c`. -/
theorem pow_mul_inv_pow (a c : ℕ) : (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ (a + c))⁻¹ = (2 ^ c)⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-- `x 2^a 2^-(a + c) = x 2^-c`. -/
theorem mul_pow_mul_inv_pow (x : ℝ≥0∞) (a c : ℕ) :
    x * 2 ^ a * ((2 : ℝ≥0∞) ^ (a + c))⁻¹ = x * (2 ^ c)⁻¹ := by
  rw [mul_assoc, pow_mul_inv_pow]

/-! ## The certified price and the port rate -/

/-- **Below `2^40` keys every certified price is at most `2^-140`.** -/
theorem certPrice_le (p : Profile) {n : ℕ} (B : ℕ) (hn : n ≤ 2 ^ 40) :
    certPrice p n B ≤ ((2 : ℝ≥0∞) ^ 140)⁻¹ := by
  refine (certPrice_le_tierPrice_of_le p B hn).trans
    ((tierPrice_mono p (show tierAt n ≤ 3 from Fin.le_last _)).trans ?_)
  cases p <;> simp only [tierPrice, tierNum, tierExp] <;> norm_num <;> ennreal_num

/-- `ρ = √(6 (u + d + 2^-168)) ≤ 2^-68` at `d ≤ 2^-140`. -/
theorem portRateAt_le {d : ℝ≥0∞} (hd : d ≤ ((2 : ℝ≥0∞) ^ 140)⁻¹) :
    Parallel.Qrpm.portRateAt d ≤ ((2 : ℝ≥0∞) ^ 68)⁻¹ :=
  (Parallel.Qrpm.rate_mono hd).trans (root_le_of_le_sq (by ennreal_num))

/-- **The terminal credit's port term**: `4096 √(6 (u + d + 2^-168)) ≤ 2^-56` at `d ≤ 2^-140`. -/
theorem entry_le {d : ℝ≥0∞} (hd : d ≤ ((2 : ℝ≥0∞) ^ 140)⁻¹) :
    4096 * Parallel.Qrpm.portRateAt d ≤ ((2 : ℝ≥0∞) ^ 56)⁻¹ :=
  (mul_le_mul' le_rfl (portRateAt_le hd)).trans (by ennreal_num)

/-! ## The per-attempt fee -/

/-- **`fSign = L (5 · 2^-88 + 2 · 2^-176)`**, the amplitude fee of one signing attempt: the
crossings and witness corrections of its `L` stopped reads and both guards. -/
noncomputable def fSign (p : Profile) : ℝ≥0∞ :=
  limit p * (5 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 176)⁻¹)

/-- **`t fSign ≤ n · 6 · 2^-51` when `B ≤ n s`.** -/
theorem attempts_mul_fSign_le_six (p : Profile) (n B : ℕ) (hB : B ≤ n * p.limit) :
    (attempts p n B : ℝ≥0∞) * fSign p ≤ n * (6 * ((2 : ℝ≥0∞) ^ 51)⁻¹) := by
  have ht : attempts p n B * limit p ≤ n * 2 ^ 37 :=
    calc attempts p n B * limit p ≤ n * p.limit * limit p :=
          Nat.mul_le_mul_right _ ((min_le_left _ _).trans hB)
      _ = n * (p.limit * limit p) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left n (by cases p <;> decide)
  have h := cast_le_users ht
  unfold fSign
  calc (attempts p n B : ℝ≥0∞) * (limit p * (5 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 176)⁻¹))
      = ((attempts p n B * limit p : ℕ) : ℝ≥0∞) *
          (5 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 176)⁻¹) := by push_cast; ring
    _ ≤ (n * 2 ^ 37) * (5 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 176)⁻¹) := by gcongr
    _ = n * (2 ^ 37 * (5 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 176)⁻¹)) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (by ennreal_num)

theorem portRateAt_le_certPrice (p : Profile) {n B : ℕ} {d : ℝ≥0∞} (hn : n ≤ 2 ^ 40)
    (hd : d ≤ certPrice p n B) : Parallel.Qrpm.portRateAt d ≤ ((2 : ℝ≥0∞) ^ 68)⁻¹ :=
  portRateAt_le (hd.trans (certPrice_le p B hn))

theorem entry_le_certPrice (p : Profile) {n B : ℕ} {d : ℝ≥0∞} (hn : n ≤ 2 ^ 40)
    (hd : d ≤ certPrice p n B) : 4096 * Parallel.Qrpm.portRateAt d ≤ ((2 : ℝ≥0∞) ^ 56)⁻¹ :=
  entry_le (hd.trans (certPrice_le p B hn))

end leanSphincs.QuantumGame.Multi.Qrpm
