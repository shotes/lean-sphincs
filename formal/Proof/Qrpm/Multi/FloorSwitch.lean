module

public import Proof.Qrpm.Multi.Floor

@[expose] public section

/-!
# The two joint permutation switches and the public fields

Scalar arithmetic only. The amplitude charges of §3.1, unrounded, for `n` keys, `t` signing
attempts, `m` slots per layer, depth `q`, `M` SHAKE sources and `Y` PRF requests:

* `switchAmp n t m q δ β = √β + √(n 2^30 δ) + √(t 2^35 δ) + √(920 δ) + 2 q √(m δ)` (`H(δ, β)`);
* `betaS n M = C 2^-256 + M² 2^-1600 + M 2^-512`, `deltaS n M = n 2^-256 + 2 M 2^-512` (SHAKE),
  `betaR Y = Y² 2^-1600`, `deltaR Y = 2^-256 + Y 2^-1440` (PRF), `C = pairCount n`;
* `fieldAmp n = √(C u)`, the split-off of noninjective public words;
* `switchRow p n B m q M Y = H(δS, βS) + H(δR, βR) + √(C u)`, at `t = attempts p n B`.

At `0 < n ≤ 2^40`, `M ≤ n 2^184`, `Y ≤ n 2^320`: both `δ ≤ 2 n 2^-256` (`deltaS_le`,
`deltaR_le`) and both `β ≤ n 2^-112` (`betaS_le`, `betaR_le`). `switchAmp_le`: with `t ≤ n 2^27`
the four fixed roots of each `H` are at most `√n 2^-56` and its query term at most
`4 q √m √n / 2^128`. `switchRow_le`: the whole row is at most `2^-25 q √m / 2^80 + 9 · 2^-56 √n`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `H(δ, β) = √β + √(n 2^30 δ) + √(t 2^35 δ) + √(920 δ) + 2 q √(m δ)`. -/
def switchAmp (n t m q : ℕ) (δ β : ℝ≥0∞) : ℝ≥0∞ :=
  β ^ (2⁻¹ : ℝ) + ((n : ℝ≥0∞) * 2 ^ 30 * δ) ^ (2⁻¹ : ℝ) + ((t : ℝ≥0∞) * 2 ^ 35 * δ) ^ (2⁻¹ : ℝ) +
    (920 * δ) ^ (2⁻¹ : ℝ) + 2 * q * ((m : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ)

/-- `βS = C 2^-256 + M² 2^-1600 + M 2^-512`. -/
def betaS (n M : ℕ) : ℝ≥0∞ :=
  (pairCount n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + (M : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ +
    M * ((2 : ℝ≥0∞) ^ 512)⁻¹

/-- `δS = n 2^-256 + 2 M 2^-512`. -/
def deltaS (n M : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * M * ((2 : ℝ≥0∞) ^ 512)⁻¹

/-- `βR = Y² 2^-1600`. -/
def betaR (Y : ℕ) : ℝ≥0∞ := (Y : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹

/-- `δR = 2^-256 + Y 2^-1440`: the `1,440`-bit unrevealed remainder of a request. -/
def deltaR (Y : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 256)⁻¹ + Y * ((2 : ℝ≥0∞) ^ 1440)⁻¹

/-- `√(C u)`: noninjective public words. -/
def fieldAmp (n : ℕ) : ℝ≥0∞ := ((pairCount n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `H(δS, βS) + H(δR, βR) + √(C u)`. -/
def switchRow (p : Profile) (n B m q M Y : ℕ) : ℝ≥0∞ :=
  switchAmp n (attempts p n B) m q (deltaS n M) (betaS n M) +
    switchAmp n (attempts p n B) m q (deltaR Y) (betaR Y) + fieldAmp n

/-! ## Monotonicity -/

theorem switchAmp_mono {n n' t t' m m' q q' : ℕ} {δ δ' β β' : ℝ≥0∞} (hn : n ≤ n') (ht : t ≤ t')
    (hm : m ≤ m') (hq : q ≤ q') (hδ : δ ≤ δ') (hβ : β ≤ β') :
    switchAmp n t m q δ β ≤ switchAmp n' t' m' q' δ' β' := by
  unfold switchAmp; gcongr

theorem betaS_mono {n n' M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') : betaS n M ≤ betaS n' M' := by
  have : pairCount n ≤ pairCount n' := pairCount_mono hn
  unfold betaS; gcongr

theorem deltaS_mono {n n' M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') : deltaS n M ≤ deltaS n' M' := by
  unfold deltaS; gcongr

theorem betaR_mono {Y Y' : ℕ} (h : Y ≤ Y') : betaR Y ≤ betaR Y' := by unfold betaR; gcongr

theorem deltaR_mono {Y Y' : ℕ} (h : Y ≤ Y') : deltaR Y ≤ deltaR Y' := by unfold deltaR; gcongr

theorem fieldAmp_mono {n n' : ℕ} (h : n ≤ n') : fieldAmp n ≤ fieldAmp n' := by
  have : pairCount n ≤ pairCount n' := pairCount_mono h
  unfold fieldAmp; gcongr

/-! ## The four switch parameters -/

/-- `C ≤ n 2^40` below `2^40` keys. -/
theorem pairCount_le {n : ℕ} (hn : n ≤ 2 ^ 40) : (pairCount n : ℝ≥0∞) ≤ n * 2 ^ 40 := by
  have : pairCount n ≤ n * 2 ^ 40 := by
    rw [pairCount, Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le n 1).trans hn))
  exact_mod_cast this

/-- A root of a mass `≤ n 2^-112` is at most `√n 2^-56`. -/
theorem root_le_users_56 {n : ℕ} {x : ℝ≥0∞} (h : x ≤ n * ((2 : ℝ≥0∞) ^ 112)⁻¹) :
    x ^ (2⁻¹ : ℝ) ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ :=
  (ENNReal.rpow_le_rpow h (by norm_num)).trans (root_users_le (by ennreal_num))

theorem deltaS_le {n M : ℕ} (hM : M ≤ n * 2 ^ 184) :
    deltaS n M ≤ 2 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := cast_le_users hM
  unfold deltaS
  calc _ ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * (n * 2 ^ 184) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
        gcongr
    _ = n * (((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * 2 ^ 184 * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by ring
    _ ≤ n * (2 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by gcongr; ennreal_num
    _ = _ := by ring

theorem deltaR_le {n Y : ℕ} (h0 : 0 < n) (hY : Y ≤ n * 2 ^ 320) (hn : n ≤ 2 ^ 40) :
    deltaR Y ≤ 2 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := cast_le_abs hY hn
  unfold deltaR
  calc _ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 ^ (40 + 320) * ((2 : ℝ≥0∞) ^ 1440)⁻¹ := by gcongr
    _ ≤ 2 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by ennreal_num
    _ ≤ n * (2 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := le_users h0 _
    _ = _ := by ring

theorem betaS_le {n M : ℕ} (h0 : 0 < n) (hM : M ≤ n * 2 ^ 184) (hn : n ≤ 2 ^ 40) :
    betaS n M ≤ n * ((2 : ℝ≥0∞) ^ 112)⁻¹ := by
  have h := cast_le_users hM
  have ha := cast_le_abs hM hn
  have hm : (M : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ ≤
      n * ((2 ^ (40 + 184) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹) :=
    le_trans (by gcongr) (le_users h0 _)
  unfold betaS
  calc _ ≤ (n * 2 ^ 40) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
        n * ((2 ^ (40 + 184) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹) +
        (n * 2 ^ 184) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
        gcongr
        exact pairCount_le hn
    _ = n * (2 ^ 40 * ((2 : ℝ≥0∞) ^ 256)⁻¹ + (2 ^ 224 : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ +
        2 ^ 184 * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by ring
    _ ≤ _ := by gcongr; ennreal_num

theorem betaR_le {n Y : ℕ} (h0 : 0 < n) (hY : Y ≤ n * 2 ^ 320) (hn : n ≤ 2 ^ 40) :
    betaR Y ≤ n * ((2 : ℝ≥0∞) ^ 112)⁻¹ := by
  have h := cast_le_abs hY hn
  unfold betaR
  calc _ ≤ (2 ^ (40 + 320) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := by gcongr
    _ ≤ ((2 : ℝ≥0∞) ^ 112)⁻¹ := by ennreal_num
    _ ≤ _ := le_users h0 _

/-! ## One switch -/

/-- **One switch**: `H(δ, β) ≤ 4 q √m √n / 2^128 + 4 · 2^-56 √n` at `δ ≤ 2 n 2^-256`,
`β ≤ n 2^-112` and `t ≤ n 2^27`. -/
theorem switchAmp_le {n t m q : ℕ} {δ β : ℝ≥0∞} (hn : n ≤ 2 ^ 40) (ht : t ≤ n * 2 ^ 27)
    (hδ : δ ≤ 2 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹) (hβ : β ≤ n * ((2 : ℝ≥0∞) ^ 112)⁻¹) :
    switchAmp n t m q δ β ≤
      4 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        4 * ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹) := by
  have hu : ((2 : ℝ≥0∞) ^ 256)⁻¹ = (((2 : ℝ≥0∞) ^ 128)⁻¹) ^ 2 := by
    rw [← ENNReal.inv_pow, ← pow_mul]
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  have ht' : (t : ℝ≥0∞) ≤ n * 2 ^ 27 := by exact_mod_cast ht
  have hsq : ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = n := Grades.sq_rpow_inv_two _
  have r2 : ((n : ℝ≥0∞) * 2 ^ 30 * δ) ^ (2⁻¹ : ℝ) ≤
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
    refine root_le_users_56 ?_
    calc (n : ℝ≥0∞) * 2 ^ 30 * δ ≤ n * 2 ^ 30 * (2 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by gcongr
      _ = n * (n * (2 ^ 31 * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by ring
      _ ≤ n * (2 ^ 40 * (2 ^ 31 * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by gcongr
      _ ≤ _ := by gcongr; ennreal_num
  have r3 : ((t : ℝ≥0∞) * 2 ^ 35 * δ) ^ (2⁻¹ : ℝ) ≤
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
    refine root_le_users_56 ?_
    calc (t : ℝ≥0∞) * 2 ^ 35 * δ ≤ (n * 2 ^ 27) * 2 ^ 35 * (2 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
          gcongr
      _ = n * (n * (2 ^ 63 * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by ring
      _ ≤ n * (2 ^ 40 * (2 ^ 63 * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by gcongr
      _ ≤ _ := by gcongr; ennreal_num
  have r4 : (920 * δ) ^ (2⁻¹ : ℝ) ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
    refine root_le_users_56 ?_
    calc 920 * δ ≤ 920 * (2 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by gcongr
      _ = n * (1840 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by ring
      _ ≤ _ := by gcongr; ennreal_num
  have r5 : ((m : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) ≤
      (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2 * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
    rw [root_mul]
    gcongr
    refine root_le_of_le_sq (hδ.trans ?_)
    rw [mul_pow, mul_pow, hsq, hu]
    gcongr
    norm_num
  unfold switchAmp
  calc _ ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ +
        (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ +
        (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ +
        (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ +
        2 * q * ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) *
          (2 * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹)) := by
        gcongr
        exact root_le_users_56 hβ
    _ = _ := by ring

/-- **Both switches**: `H(δS, βS) + H(δR, βR) ≤ 8 q √m √n / 2^128 + 8 · 2^-56 √n`. -/
theorem switches_le (p : Profile) {n B m q M Y : ℕ} (h0 : 0 < n) (hn : n ≤ 2 ^ 40)
    (hM : M ≤ n * 2 ^ 184) (hY : Y ≤ n * 2 ^ 320) :
    switchAmp n (attempts p n B) m q (deltaS n M) (betaS n M) +
        switchAmp n (attempts p n B) m q (deltaR Y) (betaR Y) ≤
      8 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        8 * ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹) := by
  have ht := attempts_le p n B
  calc _ ≤ (4 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        4 * ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹)) +
        (4 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        4 * ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹)) :=
        add_le_add (switchAmp_le hn ht (deltaS_le hM) (betaS_le h0 hM hn))
          (switchAmp_le hn ht (deltaR_le h0 hY hn) (betaR_le h0 hY hn))
    _ = _ := by ring

/-- `√(C u) ≤ 2^-56 √n` below `2^40` keys. -/
theorem fieldAmp_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    fieldAmp n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  unfold fieldAmp
  refine root_le_users_56 ?_
  calc (pairCount n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤ (n * 2 ^ 40) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
        gcongr; exact pairCount_le hn
    _ = n * (2 ^ 40 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- **The switch row**: `H(δS, βS) + H(δR, βR) + √(C u) ≤ 2^-25 q √m / 2^80 + 9 · 2^-56 √n`. -/
theorem switchRow_le (p : Profile) {n B m q M Y : ℕ} (h0 : 0 < n) (hn : n ≤ 2 ^ 40)
    (hM : M ≤ n * 2 ^ 184) (hY : Y ≤ n * 2 ^ 320) :
    switchRow p n B m q M Y ≤ ((2 : ℝ≥0∞) ^ 25)⁻¹ * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2 ^ 80 +
      9 * ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 56)⁻¹) := by
  have hr := root_le_pow hn
  set x := (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ))
  set r := (n : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  unfold switchRow
  calc _ ≤ 8 * x * r * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 8 * (r * ((2 : ℝ≥0∞) ^ 56)⁻¹) +
        r * ((2 : ℝ≥0∞) ^ 56)⁻¹ :=
        add_le_add (switches_le p h0 hn hM hY) (fieldAmp_le hn)
    _ ≤ 8 * x * 2 ^ 20 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 8 * (r * ((2 : ℝ≥0∞) ^ 56)⁻¹) +
        r * ((2 : ℝ≥0∞) ^ 56)⁻¹ := by gcongr
    _ = (8 * 2 ^ 20 * ((2 : ℝ≥0∞) ^ 48)⁻¹) * x * ((2 : ℝ≥0∞) ^ 80)⁻¹ +
        9 * (r * ((2 : ℝ≥0∞) ^ 56)⁻¹) := by
        rw [show (2 : ℝ≥0∞) ^ 128 = 2 ^ 48 * 2 ^ 80 by rw [← pow_add],
          ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness))]
        ring
    _ ≤ ((2 : ℝ≥0∞) ^ 25)⁻¹ * x * ((2 : ℝ≥0∞) ^ 80)⁻¹ + 9 * (r * ((2 : ℝ≥0∞) ^ 56)⁻¹) := by
        gcongr; ennreal_num
    _ = _ := by rw [div_eq_mul_inv]

end
end leanSphincs.QuantumGame.Multi.Qrpm
