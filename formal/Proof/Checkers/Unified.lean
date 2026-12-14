module

public import Proof.Checkers.Covers

@[expose] public section

/-! Pure decidable rational checker for the unified Monotone-Poissonization + Cell-Thinning + Bellman
small-budget bound (`Proof/Unified/ThinningCert.lean`). No proof is imported, so certificates evaluate
fast under `decide +kernel`. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.Unified

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-- A big-count cell `(n4?, n5, n6, n7, n8)`. When `n4? = none`, counts `{0..4}` are pooled in `pSm`;
when `n4? = some k4`, exact `k4` bins have count `4` and `{0..3}` are pooled in `pSm3`. -/
abbrev UCell := Option ℕ × ℕ × ℕ × ℕ × ℕ

def defUCell : UCell := (none, 0, 0, 0, 0)

def n4OfQ (c : UCell) : ℕ := c.1.getD 0

def smCutQ (c : UCell) : ℕ := if c.1.isSome then 4 else 5

def cellSumQ (c : UCell) : ℕ := n4OfQ c + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2

/-- `O(k)` kernel-fast binomial coefficient `n.choose k` via `descFactorial`. -/
def chooseFast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

def cellCountQ (M : ℕ) (c : UCell) : ℕ :=
  let n4 := n4OfQ c
  chooseFast M n4 * chooseFast (M - n4) c.2.1 * chooseFast (M - n4 - c.2.1) c.2.2.1 *
    chooseFast (M - n4 - c.2.1 - c.2.2.1) c.2.2.2.1 *
    chooseFast (M - n4 - c.2.1 - c.2.2.1 - c.2.2.2.1) c.2.2.2.2

/-- Two cells are provably disjoint if their `(n5, n6, n7, n8)` counts differ, or both split `n4` at different values. -/
def cellDisjoint (c₁ c₂ : UCell) : Bool :=
  c₁.2 != c₂.2 || (match c₁.1, c₂.1 with | some a, some b => a != b | _, _ => false)

def checkCellsDisjoint : List UCell → Bool
  | [] => true
  | c :: rest => rest.all (cellDisjoint c) && checkCellsDisjoint rest

/-- Rounded-up binary exponentiation `x ^ e` (valid for `0 ≤ x`, fuel `bits` ≥ `log2 e + 1`). -/
def powUpGo (P : ℕ) : ℕ → ℚ → ℕ → ℚ
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | bits + 1, x, e =>
      let h := powUpGo P bits (rup (x * x) P) (e / 2)
      if e % 2 = 0 then h else rup (x * h) P

/-- Rounded-down binary exponentiation `x ^ e` (valid for `0 ≤ x`, fuel `bits` ≥ `log2 e + 1`). -/
def powLoGo (P : ℕ) : ℕ → ℚ → ℕ → ℚ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 1
  | bits + 1, x, e =>
      let h := powLoGo P bits (rdown (x * x) P) (e / 2)
      if e % 2 = 0 then h else rdown (x * h) P

def powUpQ (P : ℕ) (x : ℚ) (e : ℕ) : ℚ := powUpGo P 32 x e
def powLoQ (P : ℕ) (x : ℚ) (e : ℕ) : ℚ := powLoGo P 32 x e

/-- Exact integer ceiling over `2^128` for `Ψ1R n` and `Ψ2R n` (direct `O(1)` lookup without building a 256-entry list). -/
def p1HiQ (a n : ℕ) : ℚ := (p1N a n : ℚ) / 2 ^ 128
def p2HiQ (a n : ℕ) : ℚ := (p2N a n : ℚ) / 2 ^ 128

/-- Exact integer floor over `2^64` for `Ψ1R n = ((2^a)^n - (2^a - 1)^n) / (2^a)^n`. -/
def p1LoQ (a n : ℕ) : ℚ :=
  ((2 ^ 64 * ((2 ^ a) ^ n - (2 ^ a - 1) ^ n) / (2 ^ a) ^ n : ℕ) : ℚ) / 2 ^ 64

/-- Scaled moments (`× 2^(D - H)`) of `yM`, `yN`, `yZ = yM + yN` at count `n`, rounded to 64 bits. -/
def yM1Hi (D H k a n : ℕ) : ℚ := rup ((p1HiQ a n) ^ k * (2 : ℚ) ^ (D - H)) 64
def yM1Lo (D H k a n : ℕ) : ℚ := rdown ((p1LoQ a n) ^ k * (2 : ℚ) ^ (D - H)) 64
def yM2Hi (D H k a n : ℕ) : ℚ := rup ((p2HiQ a n) ^ k * (2 : ℚ) ^ (2 * (D - H))) 64
def yMMax (D H k a n : ℕ) : ℚ := rup (((n : ℚ) / 2 ^ a) ^ k * (2 : ℚ) ^ (D - H)) 64

def yN1Hi (D H k a n : ℕ) : ℚ := rup ((k : ℚ) * (p1HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64
def yN1Lo (D H k a n : ℕ) : ℚ := rdown ((k : ℚ) * (p1LoQ a n) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64
def yN2Hi (D H k a n : ℕ) : ℚ :=
  rup (((k : ℚ) * (p2HiQ a n) ^ (k - 1) +
        ((k * (k - 1) : ℕ) : ℚ) * (p1HiQ a n) ^ 2 * (p2HiQ a n) ^ (k - 2)) *
       (2 : ℚ) ^ (2 * (D - H))) 64
def yNMax (D H k a n : ℕ) : ℚ := rup ((k : ℚ) * ((n : ℚ) / 2 ^ a) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64

def yZ1Hi (D H k a n : ℕ) : ℚ := yM1Hi D H k a n + yN1Hi D H k a n
def yZ1Lo (D H k a n : ℕ) : ℚ := yM1Lo D H k a n + yN1Lo D H k a n
def yZ2Hi (D H k a n : ℕ) : ℚ :=
  rup (yM2Hi D H k a n +
    2 * (k : ℚ) * (p1HiQ a n) * (p2HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (2 * (D - H)) +
    yN2Hi D H k a n) 64
def yZMax (D H k a n : ℕ) : ℚ := yMMax D H k a n + yNMax D H k a n

/-- Variable selector: `0 = P (yM)`, `1 = C (yN)`, `2 = Z (yM + yN)`. -/
def varM1Hi (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM1Hi D H k a n else if var = 1 then yN1Hi D H k a n else yZ1Hi D H k a n

def varM1Lo (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM1Lo D H k a n else if var = 1 then yN1Lo D H k a n else yZ1Lo D H k a n

def varM2Hi (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM2Hi D H k a n else if var = 1 then yN2Hi D H k a n else yZ2Hi D H k a n

def varMax (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yMMax D H k a n else if var = 1 then yNMax D H k a n else yZMax D H k a n

/-- Poisson environment certificate (shared across all `x`-intervals; one for `exc`, one for `delta`). -/
structure PoisEnvCert where
  kMax : ℕ
  mu : ℚ
  jExp : ℕ
  sExp : ℕ
  jTail : ℕ
  pW : List ℚ         -- length 45: upper bounds on `poisW mu n` for `n = 0..44`
  pWLo : List ℚ       -- length 10: lower bounds on `poisW mu n` for `n = 0..9`
  pSmHi : ℚ
  pSmLo : ℚ
  pSm3Hi : ℚ          -- upper bound on `∑_{n<4} poisW mu n`
  pSm3Lo : ℚ          -- lower bound on `∑_{n<4} poisW mu n`
  tail : ℚ            -- Stirling upper bound on `Pr[Pois(2^b * mu) < N + kMax]`
  cells : List UCell
  cellP : List ℚ      -- upper bounds on `cellProb mu c`
  cellPLo : List ℚ    -- lower bounds on `cellProb mu c`
  restProb : ℚ        -- upper bound on `1 - ∑ cellProb`
  meanPTot : ℚ        -- upper bound on `poisIID mu (avgK (2^D * price)) 0`
  meanCTot : ℚ        -- upper bound on `poisIID mu (avgK (2^D * priceNear)) 0`
  restP : ℚ           -- upper bound on `2^D * restPrice`
  restC : ℚ           -- upper bound on `2^D * restNear`

def envPSmHi (env : PoisEnvCert) (c : UCell) : ℚ :=
  if c.1.isSome then env.pSm3Hi else env.pSmHi

def envPSmLo (env : PoisEnvCert) (c : UCell) : ℚ :=
  if c.1.isSome then env.pSm3Lo else env.pSmLo

/-- Precomputed per-cell conditional mean upper/lower bounds. -/
def cellMeanHi (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range (smCutQ c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM1Hi D H k a var n).sum
  (n4OfQ c : ℚ) * varM1Hi D H k a var 4 +
    (c.2.1 : ℚ) * varM1Hi D H k a var 5 + (c.2.2.1 : ℚ) * varM1Hi D H k a var 6 +
    (c.2.2.2.1 : ℚ) * varM1Hi D H k a var 7 + (c.2.2.2.2 : ℚ) * varM1Hi D H k a var 8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

/-- Conditional mean upper bound with optional 5-cap (`isCap5 = true` replaces `n ∈ {6, 7, 8}` means by `yMMax 5`). -/
def cellMeanHiCap5 (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range (smCutQ c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM1Hi D H k a var n).sum
  let cap := isCap5 && decide (var = 0)
  let m6 := if cap then yMMax D H k a 5 else varM1Hi D H k a var 6
  let m7 := if cap then yMMax D H k a 5 else varM1Hi D H k a var 7
  let m8 := if cap then yMMax D H k a 5 else varM1Hi D H k a var 8
  (n4OfQ c : ℚ) * varM1Hi D H k a var 4 +
    (c.2.1 : ℚ) * varM1Hi D H k a var 5 + (c.2.2.1 : ℚ) * m6 +
    (c.2.2.2.1 : ℚ) * m7 + (c.2.2.2.2 : ℚ) * m8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

def cellMeanLo (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range (smCutQ c)).map fun n => (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo D H k a var n).sum
  (n4OfQ c : ℚ) * varM1Lo D H k a var 4 +
    (c.2.1 : ℚ) * varM1Lo D H k a var 5 + (c.2.2.1 : ℚ) * varM1Lo D H k a var 6 +
    (c.2.2.2.1 : ℚ) * varM1Lo D H k a var 7 + (c.2.2.2.2 : ℚ) * varM1Lo D H k a var 8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

/-- Upper bound on the single-bin variance `E[X^2] - E[X]^2` at fixed count `n`. -/
def varBinHi (D H k a var n : ℕ) : ℚ :=
  let v := varM2Hi D H k a var n - varM1Lo D H k a var n ^ 2
  if v ≤ 0 then 0 else v

/-- Upper bound on the conditional variance of `∑_l varMark var (marksAt l d)` under `cellExpect μ c`. -/
def cellVarHi (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let Ksm := smCutQ c
  let smM2 := ((List.range Ksm).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM2Hi D H k a var n).sum
  let smM1Lo := ((List.range Ksm).map fun n => (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo D H k a var n).sum
  let smV := let v := smM2 - smM1Lo ^ 2; if v ≤ 0 then 0 else v
  (n4OfQ c : ℚ) * varBinHi D H k a var 4 +
    (c.2.1 : ℚ) * varBinHi D H k a var 5 + (c.2.2.1 : ℚ) * varBinHi D H k a var 6 +
    (c.2.2.2.1 : ℚ) * varBinHi D H k a var 7 + (c.2.2.2.2 : ℚ) * varBinHi D H k a var 8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * smV

/-- Verify a `PoisEnvCert`. -/
def checkPoisEnv (D H b k a N : ℕ) (env : PoisEnvCert) : Bool :=
  let S := N + env.kMax
  let m := S - 1
  let lam := (2 ^ b : ℚ) * env.mu
  let delta := lam - (m : ℚ)
  let eLo := delta * delta / (2 * (m : ℚ)) - delta * delta * delta / (3 * (m : ℚ) * (m : ℚ))
  let cellSumP := env.cellPLo.sum
  let sumP := ((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi D H k a n).sum
  let sumC := ((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi D H k a n).sum
  let tail44 := env.pW.getD 44 0 / (1 - env.mu / 45)
  let cellsMeanPLo := (env.cells.zip env.cellPLo).map (fun p => p.2 * cellMeanLo D H b k a 0 env p.1) |>.sum
  let cellsMeanCLo := (env.cells.zip env.cellPLo).map (fun p => p.2 * cellMeanLo D H b k a 1 env p.1) |>.sum
  decide (0 < env.mu) &&
  decide (env.mu < 45) &&
  decide (env.mu < (2 : ℚ) ^ env.sExp) &&
  decide (2 ^ b < 2 ^ 32) &&
  decide (2 ≤ S) &&
  decide (0 < delta) &&
  decide (0 ≤ eLo) &&
  decide (0 < env.tail) &&
  decide (env.tail < 1) &&
  -- Stirling lower tail check: `lam^2 ≤ tail^2 * delta^2 * (628/100 * m) * expLow(eLo)^2`
  decide (lam * lam ≤ env.tail * env.tail * delta * delta * ((628 / 100 : ℚ) * (m : ℚ)) *
    (expLow eLo env.jTail 64) ^ 2) &&
  -- Poisson upper weights `pW[0..44]`
  decide (env.pW.length = 45) &&
  decide (env.pW.all fun x => decide (0 ≤ x)) &&
  decide (1 ≤ env.pW.getD 0 0 * expLow env.mu env.jExp 64) &&
  ((List.range 44).all fun n =>
    decide (env.pW.getD n 0 * env.mu ≤ ((n + 1 : ℕ) : ℚ) * env.pW.getD (n + 1) 0)) &&
  -- Poisson lower weights `pWLo[0..9]`
  decide (env.pWLo.length = 10) &&
  decide (env.pWLo.all fun x => decide (0 ≤ x)) &&
  decide (env.pWLo.getD 0 0 * expUp env.mu env.sExp 128 ≤ 1) &&
  ((List.range 9).all fun n =>
    decide (((n + 1 : ℕ) : ℚ) * env.pWLo.getD (n + 1) 0 ≤ env.pWLo.getD n 0 * env.mu)) &&
  -- Small-count probability sums (`n < 5` and `n < 4`)
  decide (((List.range 5).map fun n => env.pW.getD n 0).sum ≤ env.pSmHi) &&
  decide (env.pSmLo ≤ ((List.range 5).map fun n => env.pWLo.getD n 0).sum) &&
  decide (0 < env.pSmLo) &&
  decide (env.pSmHi ≤ 1) &&
  decide (((List.range 4).map fun n => env.pW.getD n 0).sum ≤ env.pSm3Hi) &&
  decide (env.pSm3Lo ≤ ((List.range 4).map fun n => env.pWLo.getD n 0).sum) &&
  decide (0 < env.pSm3Lo) &&
  decide (env.pSm3Hi ≤ 1) &&
  -- Cells pairwise disjointness and probability bounds
  checkCellsDisjoint env.cells &&
  decide (env.cellP.length = env.cells.length) &&
  decide (env.cellPLo.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    let c := env.cells.getD i defUCell
    let n4 := n4OfQ c
    let cnt : ℚ := (cellCountQ (2 ^ b) c : ℚ)
    let pHi := cnt * env.pW.getD 4 0 ^ n4 * env.pW.getD 5 0 ^ c.2.1 * env.pW.getD 6 0 ^ c.2.2.1 *
      env.pW.getD 7 0 ^ c.2.2.2.1 * env.pW.getD 8 0 ^ c.2.2.2.2 *
      powUpQ 128 (envPSmHi env c) (2 ^ b - cellSumQ c)
    let pLo := cnt * env.pWLo.getD 4 0 ^ n4 * env.pWLo.getD 5 0 ^ c.2.1 * env.pWLo.getD 6 0 ^ c.2.2.1 *
      env.pWLo.getD 7 0 ^ c.2.2.2.1 * env.pWLo.getD 8 0 ^ c.2.2.2.2 *
      powLoQ 128 (envPSmLo env c) (2 ^ b - cellSumQ c)
    decide (cellSumQ c ≤ 2 ^ b) &&
    decide (0 ≤ env.cellPLo.getD i 0) &&
    decide (env.cellPLo.getD i 0 ≤ pLo) &&
    decide (pHi ≤ env.cellP.getD i 0)) &&
  -- Rest probability and global/rest means
  decide (0 ≤ env.restProb) &&
  decide (1 - cellSumP ≤ env.restProb) &&
  decide ((2 ^ b : ℚ) * (sumP + tail44 * (2 : ℚ) ^ (D - H)) ≤ env.meanPTot) &&
  decide ((2 ^ b : ℚ) * (sumC + tail44 * (k : ℚ) * (2 : ℚ) ^ (D - H)) ≤ env.meanCTot) &&
  decide (0 ≤ env.restP) &&
  decide (env.meanPTot - cellsMeanPLo ≤ env.restP) &&
  decide (0 ≤ env.restC) &&
  decide (env.meanCTot - cellsMeanCLo ≤ env.restC)

/-- Leaf witness for a single-cell hinge `E[(Y - thr)_+]` or tail probability `Pr[Y > thr]` bound.
- `mode = 0`: trivial bound (`cellMeanHiCap5` for hinge, `1` for prob)
- `mode = 1`: positive-tail Chernoff (`t > 0`), using `ClassLaw (T = 4)` on `n ∈ 4..8` when `var = 0` (and `yMMax 5` cap on `n ∈ 6..8` when `isCap5`), quadratic MGF otherwise
- `mode = 2`: negative-tail Chernoff (`t > 0`, hinge only), using `avgN_classLaw_antitone (T = 4)` on `n ∈ 4..8` when `var = 0` (and `1` on `n ∈ 6..8` when `isCap5`) -/
structure ChernoffLeaf where
  mode : ℕ
  t : ℚ
  sM : ℕ          -- squaring steps for `expUp` in MGF
  jE : ℕ          -- series terms for `expLow` in Chernoff denominator / antitone ClassLaw
  mSm : ℚ         -- bound on `smAvg (exp(±t * y_sc))`
  m4 : ℚ          -- bound on `avgN (exp(±t * y_sc)) 4 0` (used only when `n4OfQ c > 0`)
  m6 : ℚ
  m7 : ℚ
  m8 : ℚ
  m9 : ℚ
  negVal : ℚ      -- only used in `mode = 2`: upper bound on `E[(thr - Y)_+]`
  val : ℚ         -- claimed upper bound

/-- Single-cell Chernoff certificate: either a direct `leaf` or a 4-bucket `ClassLaw` `split5`
on a cell `c = (n4?, 1, 0, 0, 0)` (conditioning on the `n = 5` bin's collision weight `w ∈ {0, 1, 2, ≥ 3}`). -/
inductive ChernoffCert where
  | leaf (c : ChernoffLeaf)
  | split5 (s0 s1 s2 s3 : ChernoffLeaf) (val : ℚ)

def ChernoffCert.val : ChernoffCert → ℚ
  | .leaf c => c.val
  | .split5 _ _ _ _ v => v

def defChernoffLeaf : ChernoffLeaf := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def defChernoff : ChernoffCert := .leaf defChernoffLeaf

/-- Quadratic positive MGF upper bound at count `n` (`n ≤ 4` or `var ≠ 0`):
`1 + t * m1 + ((expUp(t * ymax) - 1 - t * ymax) / ymax^2) * m2`, returning excess above `1`. -/
def quadPosExcess (D H k a var n sM : ℕ) (t : ℚ) : ℚ :=
  if n = 0 then 0
  else
    let ym := varMax D H k a var n
    let e := expUp (t * ym) sM 128
    let a2 := (e - 1 - t * ym) / (ym * ym)
    rup (t * varM1Hi D H k a var n + a2 * varM2Hi D H k a var n) 64

/-- ClassLaw (`T = 4`) positive MGF upper bound on `avgN (exp(t * yM_sc)) n 0` for `n ∈ 5..8`. -/
def classLawPosMGF (D H k a n sM : ℕ) (t : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let s1 := ((lawStates 4).map fun p =>
    (lawWt k a n p.1 p.2 : ℚ) * expUp (t * (lawY k n p.1 p.2 : ℚ) * sc) sM 64).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ)
  let eT := expUp (t * (lawY k n 4 0 : ℚ) * sc) sM 64
  rup ((s1 + rem * eT) / den) 64

/-- Quadratic negative MGF deficit `1 - avgN (exp(-t * y_sc)) n ≥ max(0, t * m1Lo - t^2/2 * m2Hi)`. -/
def quadNegDeficit (D H k a var n : ℕ) (t : ℚ) : ℚ :=
  if n = 0 then 0
  else
    let d := t * varM1Lo D H k a var n - (t * t / 2) * varM2Hi D H k a var n
    if d ≤ 0 then 0 else rdown d 64

/-- Antitone ClassLaw (`T = 4`) negative MGF upper bound on `avgN (exp(-t * yM_sc)) n 0` for `n ∈ 5..8`. -/
def classLawNegMGF (D H k a n jE : ℕ) (t : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let s1 := ((List.range 4).map fun w =>
    (lawWt k a n w 0 : ℚ) / expLow (t * (lawY k n w 0 : ℚ) * sc) jE 64).sum
  let mass0 := ((List.range 4).map fun w => lawWt k a n w 0).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - mass0 : ℕ) : ℚ)
  rup ((s1 + rem) / den) 64

/-- ClassLaw (`T = 4`) upper bound on `avgN (fun Xs => (varMark 0 Xs - thr)_+) n 0` for `n ≥ 2`. -/
def classLawHinge (D H k a n : ℕ) (thr : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let hinge (y : ℚ) : ℚ := if y ≤ thr then 0 else y - thr
  let s1 := ((lawStates 4).map fun p =>
    (lawWt k a n p.1 p.2 : ℚ) * hinge ((lawY k n p.1 p.2 : ℚ) * sc)).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ)
  let hT := hinge ((lawY k n 4 0 : ℚ) * sc)
  rup ((s1 + rem * hT) / den) 64

/-- Check a `ChernoffLeaf` on cell `c` for variable `var`, optional 5-cap `isCap5`, threshold `thr`, and `isHinge` flag. -/
def checkChernoffLeaf (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (c : UCell) (thr : ℚ) (isHinge : Bool)
    (ch : ChernoffLeaf) : Bool :=
  let n4 := n4OfQ c
  let Ksm := smCutQ c
  let cap := isCap5 && decide (var = 0)
  decide (0 ≤ ch.val) &&
  if ch.mode = 0 then
    if isHinge then decide (cellMeanHiCap5 D H b k a var isCap5 env c ≤ ch.val)
    else decide (1 ≤ ch.val)
  else if ch.mode = 1 then
    let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
    let okArgs :=
      decide (0 < ch.t) &&
      decide (0 ≤ thr) &&
      ((List.range 5).all fun n => decide (ch.t * varMax D H k a var n < (2 : ℚ) ^ ch.sM)) &&
      (if var = 0 then
        (n4 = 0 || decide (ch.t * (lawY k 4 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
        (c.2.1 = 0 || decide (ch.t * (lawY k 5 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
        (if isCap5 then
          ((c.2.2.1 = 0 && c.2.2.2.1 = 0 && c.2.2.2.2 = 0) ||
            decide (ch.t * yMMax D H k a 5 < (2 : ℚ) ^ ch.sM))
        else
          (c.2.2.1 = 0 || decide (ch.t * (lawY k 6 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
          (c.2.2.2.1 = 0 || decide (ch.t * (lawY k 7 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
          (c.2.2.2.2 = 0 || decide (ch.t * (lawY k 8 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)))
      else
        (c.2.1 = 0 || decide (ch.t * varMax D H k a var 5 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.1 = 0 || decide (ch.t * varMax D H k a var 6 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.2.1 = 0 || decide (ch.t * varMax D H k a var 7 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.2.2 = 0 || decide (ch.t * varMax D H k a var 8 < (2 : ℚ) ^ ch.sM)))
    let smEx := ((List.range Ksm).map fun n =>
      (env.pW.getD n 0 / envPSmLo env c) * quadPosExcess D H k a var n ch.sM ch.t).sum
    let b4 := if var = 0 then classLawPosMGF D H k a 4 ch.sM ch.t else 1 + quadPosExcess D H k a var 4 ch.sM ch.t
    let b6 := if var = 0 then classLawPosMGF D H k a 5 ch.sM ch.t else 1 + quadPosExcess D H k a var 5 ch.sM ch.t
    let bCap := expUp (ch.t * yMMax D H k a 5) ch.sM 64
    let b7 := if cap then bCap else if var = 0 then classLawPosMGF D H k a 6 ch.sM ch.t else 1 + quadPosExcess D H k a var 6 ch.sM ch.t
    let b8 := if cap then bCap else if var = 0 then classLawPosMGF D H k a 7 ch.sM ch.t else 1 + quadPosExcess D H k a var 7 ch.sM ch.t
    let b9 := if cap then bCap else if var = 0 then classLawPosMGF D H k a 8 ch.sM ch.t else 1 + quadPosExcess D H k a var 8 ch.sM ch.t
    let mgfProd :=
      (if n4 = 0 then 1 else powUpQ 64 ch.m4 n4) *
      (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)
    okArgs &&
    decide (0 ≤ ch.mSm) &&
    decide (1 + smEx ≤ ch.mSm) &&
    (n4 = 0 || (decide (0 ≤ ch.m4) && decide (b4 ≤ ch.m4))) &&
    (c.2.1 = 0 || (decide (0 ≤ ch.m6) && decide (b6 ≤ ch.m6))) &&
    (c.2.2.1 = 0 || (decide (0 ≤ ch.m7) && decide (b7 ≤ ch.m7))) &&
    (c.2.2.2.1 = 0 || (decide (0 ≤ ch.m8) && decide (b8 ≤ ch.m8))) &&
    (c.2.2.2.2 = 0 || (decide (0 ≤ ch.m9) && decide (b9 ≤ ch.m9))) &&
    if isHinge then
      decide (mgfProd ≤ ch.val * ch.t * expLow (ch.t * thr + 1) ch.jE 64)
    else
      decide (mgfProd ≤ ch.val * expLow (ch.t * thr) ch.jE 64)
  else if ch.mode = 2 && isHinge then
    let smDef := ((List.range Ksm).map fun n =>
      (env.pWLo.getD n 0 / envPSmHi env c) * quadNegDeficit D H k a var n ch.t).sum
    let b4 := if var = 0 then classLawNegMGF D H k a 4 ch.jE ch.t else 1 - quadNegDeficit D H k a var 4 ch.t
    let b6 := if var = 0 then classLawNegMGF D H k a 5 ch.jE ch.t else 1 - quadNegDeficit D H k a var 5 ch.t
    let b7 := if cap then 1 else if var = 0 then classLawNegMGF D H k a 6 ch.jE ch.t else 1 - quadNegDeficit D H k a var 6 ch.t
    let b8 := if cap then 1 else if var = 0 then classLawNegMGF D H k a 7 ch.jE ch.t else 1 - quadNegDeficit D H k a var 7 ch.t
    let b9 := if cap then 1 else if var = 0 then classLawNegMGF D H k a 8 ch.jE ch.t else 1 - quadNegDeficit D H k a var 8 ch.t
    let mgfProd :=
      (if n4 = 0 then 1 else powUpQ 64 ch.m4 n4) *
      (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)
    let meanHi := cellMeanHiCap5 D H b k a var isCap5 env c
    decide (0 < ch.t) &&
    decide (0 ≤ thr) &&
    decide (0 ≤ ch.mSm) &&
    decide (1 - smDef ≤ ch.mSm) &&
    (n4 = 0 || (decide (0 ≤ ch.m4) && decide (b4 ≤ ch.m4))) &&
    (c.2.1 = 0 || (decide (0 ≤ ch.m6) && decide (b6 ≤ ch.m6))) &&
    (c.2.2.1 = 0 || (decide (0 ≤ ch.m7) && decide (b7 ≤ ch.m7))) &&
    (c.2.2.2.1 = 0 || (decide (0 ≤ ch.m8) && decide (b8 ≤ ch.m8))) &&
    (c.2.2.2.2 = 0 || (decide (0 ≤ ch.m9) && decide (b9 ≤ ch.m9))) &&
    decide (0 ≤ ch.negVal) &&
    -- `exp(t * thr - 1) / t * mgfProd ≤ negVal`: split `t * thr ≥ 1` vs `< 1` via `exp(t*thr) / (e * t)`!
    decide (ch.t * thr < (2 : ℚ) ^ ch.sM) &&
    decide (expUp (ch.t * thr) ch.sM 64 * mgfProd ≤ ch.negVal * ch.t * eLowQ) &&
    decide ((if meanHi ≤ thr then 0 else meanHi - thr) + ch.negVal ≤ ch.val)
  else if ch.mode = 3 && !isHinge && !isCap5 then
    -- Cantelli one-sided Chebyshev bound: `Pr[S > thr] ≤ Var(S) / (Var(S) + (thr - E[S])^2)`
    let mHi := cellMeanHi D H b k a var env c
    let vHi := cellVarHi D H b k a var env c
    let delta := thr - mHi
    decide (0 < delta) &&
    decide (vHi ≤ ch.val * (vHi + delta * delta))
  else false

/-- Check a `ChernoffCert` (`leaf` or 4-bucket `split5`) on cell `c`. -/
def checkChernoff (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (c : UCell) (thr : ℚ) (isHinge : Bool) :
    ChernoffCert → Bool
  | .leaf ch => checkChernoffLeaf D H b k a var isCap5 env c thr isHinge ch
  | .split5 s0 s1 s2 s3 val =>
      let c0 : UCell := (c.1, 0, 0, 0, 0)
      let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
      let den : ℚ := ((2 ^ a : ℚ) ^ (5 * k))
      let w0 : ℚ := (lawWt k a 5 0 0 : ℚ)
      let w1 : ℚ := ((lawWt k a 5 1 0 + lawWt k a 5 1 1 : ℕ) : ℚ)
      let w2 : ℚ := ((lawWt k a 5 2 0 + lawWt k a 5 2 1 + lawWt k a 5 2 2 : ℕ) : ℚ)
      let w3 : ℚ := (((2 ^ a) ^ (5 * k) - lawMass k a 5 3 : ℕ) : ℚ)
      let checkB (w : ℕ) (sw : ChernoffLeaf) : Bool :=
        let yw : ℚ := (lawY k 5 w 0 : ℚ) * sc
        decide (0 ≤ sw.val) &&
        if thr ≤ yw then
          if isHinge then decide ((yw - thr) + cellMeanHi D H b k a 0 env c0 ≤ sw.val)
          else decide (1 ≤ sw.val)
        else
          checkChernoffLeaf D H b k a 0 false env c0 (thr - yw) isHinge sw
      decide (var = 0) &&
      decide (c.2.1 = 1) && decide (c.2.2.1 = 0) && decide (c.2.2.2.1 = 0) && decide (c.2.2.2.2 = 0) &&
      decide (0 ≤ thr) &&
      decide (0 ≤ val) &&
      checkB 0 s0 && checkB 1 s1 && checkB 2 s2 && checkB 3 s3 &&
      decide ((w0 * s0.val + w1 * s1.val + w2 * s2.val + w3 * s3.val) / den ≤ val)

/-- A precomputed `bellmanDelta` threshold cut `(cellIdx, rEff, pCut)` on `envD.cells[cellIdx]`. -/
structure DeltaCandCert where
  cellIdx : ℕ
  rEff : ℚ
  pCut : ChernoffCert

def checkDeltaCand (D H b k a : ℕ) (envD : PoisEnvCert) (dc : DeltaCandCert) : Bool :=
  let c := envD.cells.getD dc.cellIdx defUCell
  decide (dc.cellIdx < envD.cells.length) &&
  decide (1 / (2 : ℚ) ^ 100 ≤ dc.rEff) &&
  decide (dc.rEff ≤ 1) &&
  decide (((k + 1 : ℕ) : ℚ) * (2 - dc.rEff) ≤ 1561 * dc.rEff) &&
  decide (((k + 1 : ℕ) : ℚ) * 2 ≤ (2 : ℚ) ^ D) &&
  decide (1561 * dc.rEff ≤ (2 : ℚ) ^ D) &&
  checkChernoff D H b k a 0 false envD c (2 - dc.rEff) false dc.pCut

/-- Monotone staircase credit for `bellmanDelta` over a cell's chosen `DeltaCandCert` indices. -/
def staircaseVal (uHi1 : ℚ) (jDel : ℕ) (deltaCands : List DeltaCandCert) (prevExp : ℚ) : List ℕ → ℚ
  | [] => 0
  | j :: rest =>
      let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
      let expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) jDel 64
      let step := if prevExp ≤ expF then expF - prevExp else 0
      let keep := if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0
      step * keep + staircaseVal uHi1 jDel deltaCands (if prevExp ≤ expF then expF else prevExp) rest

/-- A precomputed threshold table of `ChernoffCert`s over all cells of `envExc`. -/
structure HingeTableCert where
  thr : ℚ
  certs : List ChernoffCert

def checkHingeTable (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (tab : HingeTableCert) : Bool :=
  decide (0 ≤ tab.thr) &&
  decide (tab.certs.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    checkChernoff D H b k a var isCap5 env (env.cells.getD i defUCell) tab.thr true
      (tab.certs.getD i defChernoff))

/-- The cells `lo, …, lo + n - 1` of `checkHingeTable`. A certificate module checks a table in several
declarations (`checkHingeCells_append`, `hingeTables_one_of_cells`): the kernel then holds the terms of
fewer cells at once. -/
def checkHingeCells (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (tab : HingeTableCert) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    checkChernoff D H b k a var isCap5 env (env.cells.getD i defUCell) tab.thr true
      (tab.certs.getD i defChernoff)

theorem checkHingeCells_append {D H b k a var : ℕ} {isCap5 : Bool} {env : PoisEnvCert} {tab : HingeTableCert}
    {lo m n : ℕ} (h₁ : checkHingeCells D H b k a var isCap5 env tab lo m = true)
    (h₂ : checkHingeCells D H b k a var isCap5 env tab (lo + m) n = true) :
    checkHingeCells D H b k a var isCap5 env tab lo (m + n) = true := by
  unfold checkHingeCells at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

/-- A one-table list passes `checkHingeTable` when its table passes the cell ranges `[0, n)`, `n` cells. -/
theorem hingeTables_one_of_cells {D H b k a var : ℕ} {isCap5 : Bool} {env : PoisEnvCert} {l : List HingeTableCert}
    (n : ℕ) (hl : l.length = 1) (hn : env.cells.length = n)
    (h0 : (decide (0 ≤ (l.getD 0 ⟨0, []⟩).thr) &&
      decide ((l.getD 0 ⟨0, []⟩).certs.length = n)) = true)
    (h : checkHingeCells D H b k a var isCap5 env (l.getD 0 ⟨0, []⟩) 0 n = true) :
    l.all (checkHingeTable D H b k a var isCap5 env) = true := by
  match l, hl with
  | [t], _ =>
    subst hn
    simp only [List.getD_cons_zero] at h0 h
    simp only [List.all_cons, List.all_nil, Bool.and_true, checkHingeTable, List.range_eq_range']
    unfold checkHingeCells at h
    rw [h0, h, Bool.true_and]

def checkProbTable (D H b k a var : ℕ) (env : PoisEnvCert) (tab : HingeTableCert) : Bool :=
  decide (0 ≤ tab.thr) &&
  decide (tab.certs.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    checkChernoff D H b k a var false env (env.cells.getD i defUCell) tab.thr false
      (tab.certs.getD i defChernoff))

def checkProbCells (D H b k a var : ℕ) (env : PoisEnvCert) (tab : HingeTableCert) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    checkChernoff D H b k a var false env (env.cells.getD i defUCell) tab.thr false
      (tab.certs.getD i defChernoff)

theorem checkProbCells_append {D H b k a var : ℕ} {env : PoisEnvCert} {tab : HingeTableCert}
    {lo m n : ℕ} (h₁ : checkProbCells D H b k a var env tab lo m = true)
    (h₂ : checkProbCells D H b k a var env tab (lo + m) n = true) :
    checkProbCells D H b k a var env tab lo (m + n) = true := by
  unfold checkProbCells at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

theorem probTables_one_of_cells {D H b k a var : ℕ} {env : PoisEnvCert} {l : List HingeTableCert}
    (n : ℕ) (hl : l.length = 1) (hn : env.cells.length = n)
    (h0 : (decide (0 ≤ (l.getD 0 ⟨0, []⟩).thr) &&
      decide ((l.getD 0 ⟨0, []⟩).certs.length = n)) = true)
    (h : checkProbCells D H b k a var env (l.getD 0 ⟨0, []⟩) 0 n = true) :
    l.all (checkProbTable D H b k a var env) = true := by
  match l, hl with
  | [t], _ =>
    subst hn
    simp only [List.getD_cons_zero] at h0 h
    simp only [List.all_cons, List.all_nil, Bool.and_true, checkProbTable, List.range_eq_range']
    unfold checkProbCells at h
    rw [h0, h, Bool.true_and]

/-- Per-cell probability tail certificate for `covFnW`: threshold `thr ≥ 0` and Chernoff bound on `Pr[P > thr]`. -/
structure CovCellCert where
  thr : ℚ
  cert : ChernoffCert

def checkCovCerts (D H b k a : ℕ) (env : PoisEnvCert) (covCerts : List CovCellCert) : Bool :=
  decide (covCerts.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    let cc := covCerts.getD i ⟨0, defChernoff⟩
    decide (0 ≤ cc.thr) &&
    checkChernoff D H b k a 0 false env (env.cells.getD i defUCell) cc.thr false cc.cert)

def checkCovCells (D H b k a : ℕ) (env : PoisEnvCert) (covCerts : List CovCellCert) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    let cc := covCerts.getD i ⟨0, defChernoff⟩
    decide (0 ≤ cc.thr) &&
    checkChernoff D H b k a 0 false env (env.cells.getD i defUCell) cc.thr false cc.cert

theorem checkCovCells_append {D H b k a : ℕ} {env : PoisEnvCert} {covCerts : List CovCellCert}
    {lo m n : ℕ} (h₁ : checkCovCells D H b k a env covCerts lo m = true)
    (h₂ : checkCovCells D H b k a env covCerts (lo + m) n = true) :
    checkCovCells D H b k a env covCerts lo (m + n) = true := by
  unfold checkCovCells at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

theorem checkCovCerts_of_cells {D H b k a : ℕ} {env : PoisEnvCert} {covCerts : List CovCellCert}
    (n : ℕ) (hn : env.cells.length = n) (hlen : covCerts.length = n)
    (h : checkCovCells D H b k a env covCerts 0 n = true) :
    checkCovCerts D H b k a env covCerts = true := by
  subst hn
  simp only [checkCovCerts, List.range_eq_range', hlen, decide_true, Bool.true_and]
  exact h

/-- Exact Multinomial `n ≥ 6` certificate for `excFn` (eliminates Poissonization inflation on `n ≥ 6`). -/
structure ExactN6Cert where
  pBin6 : ℚ      -- upper bound on `binW (1 / 2^b) (N + kMax) 6`
  pBin7 : ℚ      -- upper bound on `binW (1 / 2^b) (N + kMax) 7`
  pBin8Ge : ℚ    -- upper bound on `∑_{k ≥ 8} binW (1 / 2^b) (N + kMax) k`
  meanRest : ℚ   -- upper bound on `2^D * fresh U0 (avgMs (∑ l ∈ U0, κE * yM)) (N + kMax - 6) 0`
  price8Ge : ℚ   -- upper bound on `2^b * 2^D * ∑_{k ≥ 8} binW pM S k * E[price d | k_l0 = k]`

def checkExactN6 (D H b k a N kMax : ℕ) (n6 : ExactN6Cert) : Bool :=
  let S := N + kMax
  let M : ℕ := 2 ^ b
  let M1 : ℕ := M - 1
  let M2 : ℕ := M - 2
  let pM : ℚ := 1 / (M : ℚ)
  let qM : ℚ := (M1 : ℚ) / (M : ℚ)
  let r8 : ℚ := ((S - 8 : ℕ) : ℚ) / (9 * (M1 : ℚ))
  let pBin6Hi : ℚ := (chooseFast S 6 : ℚ) * pM ^ 6 * powUpQ 128 qM (S - 6)
  let pBin7Hi : ℚ := (chooseFast S 7 : ℚ) * pM ^ 7 * powUpQ 128 qM (S - 7)
  let pBin8Hi : ℚ := (chooseFast S 8 : ℚ) * pM ^ 8 * powUpQ 128 qM (S - 8)
  let R := S - 6
  let p0 : ℚ := 1 / (M1 : ℚ)
  let q0 : ℚ := (M2 : ℚ) / (M1 : ℚ)
  let r44 : ℚ := ((R - 44 : ℕ) : ℚ) / (45 * (M2 : ℚ))
  let sumRest : ℚ := ((List.range 44).map fun j =>
    let w := (chooseFast R j : ℚ) * p0 ^ j * (if j < 8 then powUpQ 128 q0 (R - j) else 1)
    w * yM1Hi D H k a j).sum
  let tailRest : ℚ := (chooseFast R 44 : ℚ) * p0 ^ 44 / (1 - r44) * (2 : ℚ) ^ (D - H)
  let r44M : ℚ := ((S - 44 : ℕ) : ℚ) / (45 * (M1 : ℚ))
  let sum8M : ℚ := ((List.range' 8 36).map fun j =>
    (chooseFast S j : ℚ) * pM ^ j * yM1Hi D H k a j).sum
  let tail44M : ℚ := (chooseFast S 44 : ℚ) * pM ^ 44 / (1 - r44M) * (2 : ℚ) ^ (D - H)
  decide (2 ≤ b) &&
  decide (50 ≤ S) &&
  decide (S < 2 ^ 32) &&
  decide (0 ≤ n6.pBin6) &&
  decide (pBin6Hi ≤ n6.pBin6) &&
  decide (0 ≤ n6.pBin7) &&
  decide (pBin7Hi ≤ n6.pBin7) &&
  decide (r8 < 1) &&
  decide (0 ≤ n6.pBin8Ge) &&
  decide (pBin8Hi / (1 - r8) ≤ n6.pBin8Ge) &&
  decide (r44 < 1) &&
  decide (0 ≤ n6.meanRest) &&
  decide ((M1 : ℚ) * (sumRest + tailRest) ≤ n6.meanRest) &&
  decide (r44M < 1) &&
  decide (0 ≤ n6.price8Ge) &&
  decide ((M : ℚ) * (sum8M + tail44M + n6.pBin8Ge * n6.meanRest) ≤ n6.price8Ge)

/-- ClassLaw (`T = 4`) upper bound on `avgN (fun Xs => min(xLo * a(Xs), 1 - 1/expUp(...))) n 0`
where `a(Xs) = ((varMark 0 Xs - bStar)_+ + meanRest) / (S - bStar)`, for `n ∈ {6, 7}`. -/
def classLawExc (D H k a n xLo : ℕ) (bStar meanRest : ℚ) : ℚ :=
  let S : ℚ := (2 : ℚ) ^ D
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let fVal (y : ℚ) : ℚ :=
    let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
    let a0 := h / (S - bStar)
    let lin := (xLo : ℚ) * a0
    let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
    if lin ≤ expB then lin else expB
  let s1 := ((lawStates 4).map fun p =>
    (lawWt k a n p.1 p.2 : ℚ) * fVal ((lawY k n p.1 p.2 : ℚ) * sc)).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ)
  let fT := fVal ((lawY k n 4 0 : ℚ) * sc)
  (s1 + rem * fT) / den

/-- Exact Multinomial `n ≥ 6` contribution to `excRat` (named helper to keep `checkInterval` small). -/
def excN6Val (D H b k a xLo : ℕ) (bStar bLoUb uLo binE : ℚ) (exactN6 : Option ExactN6Cert) : ℚ :=
  match exactN6 with
  | none => 0
  | some n6 =>
      let f6 := classLawExc D H k a 6 xLo bStar n6.meanRest
      let f7 := classLawExc D H k a 7 xLo bStar n6.meanRest
      let t8 :=
        if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ uLo * n6.price8Ge then
          bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge
        else uLo * n6.price8Ge
      (bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) + t8 + binE) / (2 * uLo)

/-- Sanity check that `a(y) < 1` for all `classLaw` buckets at `n ∈ {6, 7}` when `exactN6 = some n6`. -/
def okExactN6 (D H k a : ℕ) (bStar S : ℚ) (exactN6 : Option ExactN6Cert) : Bool :=
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  match exactN6 with
  | none => true
  | some n6 =>
      decide ((lawY k 6 0 0 : ℚ) * sc + n6.meanRest < S - bStar) &&
      decide ((lawY k 7 0 0 : ℚ) * sc + n6.meanRest < S - bStar)

/-- Certificate for one `x`-interval `[xLo, xHi]`. -/
structure IntervalCert where
  xLo : ℕ
  xHi : ℕ
  useBellman : Bool
  useMulDelta : Bool
  excIdx : ℕ          -- index into `excTabs` (threshold `bStarSc`)
  nearIdx : ℕ         -- index into `nearTabs` (hinge at `P_1`, only used when `useBellman`)
  p1Idx : ℕ           -- index into `p1Tabs` (prob tail at `P_1`, only used when `useBellman`)
  bLo : ℚ             -- lower bound on `budget 0 xLo`
  bHi : ℚ             -- lower bound on `budget 0 xHi` (also used for `B_min ≤ (1-ν)*budget 0 xHi`)
  rCap : ℚ            -- `s_cap = rCap * bHi`
  jDel : ℕ            -- series terms for `expLow` in `bellmanDelta`
  candChoices : List (List ℕ)  -- per cell in `envDelta.cells`, staircase of indices into `deltaCands`

/-- Binomial-tail tilt base `r`: `320` on the Bellman region (`u < 1/20`), `32` above it. -/
def binTilt (D xHi : ℕ) : ℕ := if 20 * xHi < 2 ^ D then 320 else 32

def checkInterval (D v H b k a N : ℕ) (envE envD : PoisEnvCert)
    (exactN6 : Option ExactN6Cert)
    (excTabs nearTabs p1Tabs : List HingeTableCert)
    (deltaCands : List DeltaCandCert) (iv : IntervalCert) : Bool :=
  let S : ℚ := (2 : ℚ) ^ D
  let uLo : ℚ := (iv.xLo : ℚ) / S
  let uHi : ℚ := (iv.xHi : ℚ) / S
  let Mscan := scanMb H b
  let lmaxHi := lmaxB H b iv.xHi
  let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  let xlw := (iv.xHi : ℚ) * lwHi
  let rTilt : ℕ := binTilt D iv.xHi
  let binE := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1)
  let binD := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envD.kMax + 1)
  let excTab := excTabs.getD iv.excIdx ⟨0, []⟩
  let bStar := excTab.thr
  let cStar := bStar / (1 - bStar / S) - 1
  -- Upper bound on `budget 0 x` for `x ≥ xLo`: `budget 0 x ≤ (1 - uLo) * exp(-uLo) ≤ (1 - uLo) / expLow(uLo)`
  let bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
  -- Exc ratio
  let excCells := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := (excTab.certs.getD i defChernoff).val
    let a0 := h / (S - bStar)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
        1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  let excN6 : ℚ := excN6Val D H b k a iv.xLo bStar bLoUb uLo binE exactN6
  let excRat := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo) + excN6
  -- Loss ratio `(1 - budget 0 x) / (2 * x * ν)`
  let lossRat := (1 - iv.bLo) / (2 * uLo)
  -- `gNew` and `x * ν * landing * wbar * price` terms (divided by `2 * x * ν`)
  let meanP_mul := envE.meanPTot / (1 - envE.tail) + S * binE
  let gNewRat := (lwHi / 2) * (meanP_mul * (1 + (if iv.useBellman then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)))
  let price2Rat := (uHi * lwHi / 2) * meanP_mul
  -- Common `probeFactor` / `wMinOf` lower bounds on `[xLo, xHi]`
  let pfLo := 1 - 1 / (S - (iv.xHi : ℚ))
  let wMinArg := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  let wMinLo := 1 / expUp wMinArg 10 64
  let covAQ : ℚ := (N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
  let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)
  let l1Q : ℚ := covAQ + uHi * c1Q
  -- Common sanity checks
  let okCommon :=
    decide (1 ≤ iv.xLo) &&
    decide (iv.xLo ≤ iv.xHi) &&
    decide (2 * iv.xHi < 2 ^ D) &&
    decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
    decide (((rTilt - 1 : ℕ) : ℚ) * xlw < 4096) &&
    decide (wMinArg < 16) &&
    decide (iv.excIdx < excTabs.length) &&
    decide (0 ≤ bStar) && decide (bStar < S) &&
    decide (0 ≤ cStar) && decide (uLo * cStar < 16) &&
    (decide (cStar ≤ 1) || decide ((1 - uLo) * expUp (uLo * cStar) 14 64 ≤ 1)) &&
    -- `bLo ≤ budget 0 xLo` and `bHi ≤ (1 - 1/S) * budget 0 xHi` (via Bernoulli or `expUp`)
    decide (0 ≤ iv.bLo) &&
    (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
      (decide ((iv.xLo : ℚ) / (S - 1) < 16) &&
       decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
    decide (0 ≤ iv.bHi) &&
    (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
      (decide ((iv.xHi : ℚ) / (S - 1) < 16) &&
       decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
    -- All `a0 < 1` in `excCells` (and `a6, a7 < 1` when `exactN6.isSome`)
    ((List.range envE.cells.length).all fun i =>
      let h := (excTab.certs.getD i defChernoff).val
      decide (h < S - bStar)) &&
    okExactN6 D H k a bStar S exactN6
  -- Target upper bound on total ratio:
  -- `cHit = 1 - 2^32 / 2^D`, target is `(2*x + 2)*ν`, so we require ratio `≤ (1 - 2^(-40)) * (1 + 1 / xHi)`!
  let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
  -- `hExtraRate` bound via `nearTab` (hinge at `P_1`) and `p1Tab` (prob tail at `P_1`)
  let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
  let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
  let useTabs := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
    decide (nearTab.thr = p1Tab.thr)
  let p1Thr := if useTabs then p1Tab.thr else 0
  let p1Hinge :=
    if useTabs then
      let nearCells := ((List.range envE.cells.length).map fun i =>
        envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum
      (nearCells + envE.restP) / (1 - envE.tail) + S * binE
    else meanP_mul
  let p1Prob :=
    if useTabs then
      let p1Cells := ((List.range envE.cells.length).map fun i =>
        envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum
      (p1Cells + envE.restProb) / (1 - envE.tail) + binE
    else 1
  -- `covFnW` ratio via exact per-cell quadratic moment bound `E[P^2] ≤ m^2 + v`
  let covCells := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let c := envE.cells.getD i defUCell
    let m := cellMeanHi D H b k a 0 envE c
    let v := cellVarHi D H b k a 0 envE c
    let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
    p * (if lin ≤ 1 then lin else 1)).sum
  let covRat := ((covCells + envE.restProb) / (1 - envE.tail) + binE) / 2
  if !iv.useBellman then
    -- Pure `RouteOnlyA` (`large_seedFree_boundOnlyA`): ZERO `covRat`, ZERO `hRat`, ZERO `nearDropRat`!
    okCommon &&
    decide (lossRat + excRat + gNewRat ≤ targetRat)
  else
    let ccArg := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo := 1 / expUp ccArg 10 64
    let dcap := iv.bHi / 1561
    let sCap := iv.rCap * iv.bHi
    let hRat := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    -- `bellmanDelta` staircase lower bound on `envD.cells`!
    let okCands :=
      decide (iv.candChoices.length = envD.cells.length) &&
      ((List.range envD.cells.length).all fun i =>
        (iv.candChoices.getD i []).all fun j =>
          let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
          decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap))
    let uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    let dlbPois := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
    let dlbRat : ℚ :=
      if iv.useMulDelta then
        dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else
        dlbPosRat - dcapRatHi * (envD.tail + binD)
    -- `cNearDrop` bound: `(2^32 / S) * (sCap + 3 * dcap) / 2`
    let nearDropRat := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    okCommon &&
    decide (2 ≤ iv.xLo) &&
    decide (0 < iv.bHi) &&
    decide (0 ≤ iv.rCap) && decide (iv.rCap ≤ 1) &&
    decide (ccArg < 16) &&
    -- `BellmanParams`: `sCap + 3 * dcap ≤ (1/2) * (1 - ν) * pfLo * bHi` and `≤ pfLo * ccLo * bHi`
    decide (sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi) &&
    decide (sCap + 3 * dcap ≤ pfLo * ccLo * iv.bHi) &&
    -- `hExtraRate_le_capped` hypotheses (branch 1: `price < 3ν`; branch 2: `price ≤ P_1`)
    decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi) &&
    decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap + wMinLo * pfLo * (3 * uHi) ≤ wMinLo * pfLo) &&
    decide (l1Q + uHi * p1Thr ≤ wMinLo * pfLo * iv.bHi) &&
    decide (l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo) &&
    okCands &&
    decide (0 ≤ dlbRat) &&
    decide (lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat)

/-- Verify that a list of intervals covers `[1, qCut]` contiguously. -/
def checkIntervalsCover (qCut : ℕ) : ℕ → List IntervalCert → Bool
  | cur, [] => decide (qCut < cur)
  | cur, iv :: rest =>
      decide (iv.xLo ≤ cur) && decide (cur ≤ iv.xHi) &&
      checkIntervalsCover qCut (iv.xHi + 1) rest

/-- Complete unified small-budget certificate covering `x ∈ [1, qCut]`. -/
structure UnifiedCert where
  qCut : ℕ
  envExc : PoisEnvCert
  envDelta : PoisEnvCert
  exactN6 : Option ExactN6Cert
  excTabs : List HingeTableCert
  nearTabs : List HingeTableCert
  p1Tabs : List HingeTableCert
  deltaCands : List DeltaCandCert
  intervals : List IntervalCert

def checkUnifiedCert (D v H b k a N : ℕ) (cert : UnifiedCert) : Bool :=
  decide (H ≤ D) &&
  decide (4 ≤ k) &&
  decide (1 ≤ cert.qCut) &&
  checkPoisEnv D H b k a N cert.envExc &&
  checkPoisEnv D H b k a N cert.envDelta &&
  (match cert.exactN6 with | none => true | some n6 => checkExactN6 D H b k a N cert.envExc.kMax n6) &&
  cert.excTabs.all (checkHingeTable D H b k a 0 cert.exactN6.isSome cert.envExc) &&
  cert.nearTabs.all (checkHingeTable D H b k a 0 false cert.envExc) &&
  cert.p1Tabs.all (checkProbTable D H b k a 0 cert.envExc) &&
  cert.deltaCands.all (checkDeltaCand D H b k a cert.envDelta) &&
  checkIntervalsCover cert.qCut 1 cert.intervals &&
  cert.intervals.all (checkInterval D v H b k a N cert.envExc cert.envDelta cert.exactN6
    cert.excTabs cert.nearTabs cert.p1Tabs cert.deltaCands)

theorem list_all_append {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : l₁.all p = true) (h₂ : l₂.all p = true) : (l₁ ++ l₂).all p = true := by
  simp [List.all_append, h₁, h₂]

theorem list_all_imp {α : Type*} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    {l : List α} (hl : l.all p = true) : l.all q = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hl ⊢
      exact ⟨h x hl.1, ih hl.2⟩

/-! ### Fast `O(n)` / `O(log n)` kernel interval checker

`checkInterval` above is kept verbatim for `ThinningCert.lean` soundness. The definitions below
precompute interval-independent tables (`UnifiedFastAux`, checked once in `UEnv`) and use a balanced
binary tree (`BinTree`) plus lockstep list folds so each interval runs in `O(cells + |rGrid|)`
instead of `O(cells² + choices · |deltaCands|)`. `checkInterval_of_fast` lifts a fast check directly
to `checkInterval = true`. -/

/-- Balanced binary tree for `O(log n)` indexed lookup in the kernel (`decide +kernel`). -/
inductive BinTree (α : Type) where
  | empty
  | leaf (v : α)
  | node (sz : ℕ) (l r : BinTree α)

def BinTree.getD {α : Type} : BinTree α → ℕ → α → α
  | .empty, _, d => d
  | .leaf v, 0, _ => v
  | .leaf _, _ + 1, d => d
  | .node sz l r, i, d => if i < sz then l.getD i d else r.getD (i - sz) d

def BinTree.toList {α : Type} : BinTree α → List α
  | .empty => []
  | .leaf v => [v]
  | .node _ l r => l.toList ++ r.toList

def BinTree.checkWf {α : Type} : BinTree α → Option ℕ
  | .empty => some 0
  | .leaf _ => some 1
  | .node sz l r =>
      match l.checkWf, r.checkWf with
      | some nl, some nr => if sz == nl then some (nl + nr) else none
      | _, _ => none

def BinTree.ofListAux {α : Type} : ℕ → List α → BinTree α × List α
  | 0, xs => (.empty, xs)
  | 1, x :: xs => (.leaf x, xs)
  | 1, [] => (.empty, [])
  | n + 2, xs =>
      let half := (n + 2) / 2
      let (l, xs1) := BinTree.ofListAux half xs
      let (r, xs2) := BinTree.ofListAux (n + 2 - half) xs1
      (.node half l r, xs2)

def BinTree.ofList {α : Type} (xs : List α) : BinTree α :=
  (BinTree.ofListAux xs.length xs).1

private theorem list_getD_append {α : Type} :
    ∀ (l r : List α) (i : ℕ) (d : α),
      (l ++ r).getD i d = if i < l.length then l.getD i d else r.getD (i - l.length) d
  | [], _, _, _ => by simp
  | _ :: _, _, 0, _ => by simp
  | _ :: l, r, i + 1, d => by
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      rw [list_getD_append l r i d]
      by_cases h : i < l.length
      · simp [h, Nat.succ_lt_succ h]
      · have h' : ¬ i + 1 < l.length + 1 := by omega
        simp [h, h']

private theorem list_getD_map_of_lt {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : ℕ) (da : α) (db : β), i < xs.length →
      (xs.map f).getD i db = f (xs.getD i da)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, da, db, h => list_getD_map_of_lt f xs i da db (Nat.lt_of_succ_lt_succ h)

theorem BinTree.checkWf_length {α : Type} :
    ∀ {t : BinTree α} {n : ℕ}, t.checkWf = some n → t.toList.length = n
  | .empty, _, h => by simp [BinTree.checkWf] at h; subst h; rfl
  | .leaf _, _, h => by simp [BinTree.checkWf] at h; subst h; rfl
  | .node sz l r, n, h => by
      simp only [BinTree.checkWf] at h
      cases hl : l.checkWf with
      | none => simp [hl] at h
      | some nl =>
        cases hr : r.checkWf with
        | none => simp [hl, hr] at h
        | some nr =>
          simp only [hl, hr] at h
          split at h
          · injection h with h; subst h
            simp [BinTree.toList, BinTree.checkWf_length hl, BinTree.checkWf_length hr]
          · contradiction

theorem BinTree.getD_eq_toList_getD {α : Type} :
    ∀ {t : BinTree α} {n : ℕ}, t.checkWf = some n →
      ∀ (i : ℕ) (d : α), t.getD i d = t.toList.getD i d
  | .empty, _, _, _, _ => rfl
  | .leaf v, _, _, i, d => by cases i <;> rfl
  | .node sz l r, _, h, i, d => by
      simp only [BinTree.checkWf] at h
      cases hl : l.checkWf with
      | none => simp [hl] at h
      | some nl =>
        cases hr : r.checkWf with
        | none => simp [hl, hr] at h
        | some nr =>
          simp only [hl, hr] at h
          split at h
          · rename_i hsz
            have hsz' : sz = nl := beq_iff_eq.mp hsz
            have hlen : l.toList.length = sz := by rw [BinTree.checkWf_length hl, hsz']
            simp only [BinTree.getD, BinTree.toList]
            rw [list_getD_append, hlen]
            split
            · exact BinTree.getD_eq_toList_getD hl i d
            · exact BinTree.getD_eq_toList_getD hr (i - sz) d
          · contradiction

private theorem BinTree.ofListAux_spec {α : Type} :
    ∀ (n : ℕ) (xs : List α), n ≤ xs.length →
      (BinTree.ofListAux n xs).1.checkWf = some n ∧
      (BinTree.ofListAux n xs).1.toList ++ (BinTree.ofListAux n xs).2 = xs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hle
    match n with
    | 0 => simp [BinTree.ofListAux, BinTree.checkWf, BinTree.toList]
    | 1 =>
      cases xs with
      | nil => simp at hle
      | cons x xs' => simp [BinTree.ofListAux, BinTree.checkWf, BinTree.toList]
    | n + 2 =>
      simp only [BinTree.ofListAux]
      have h1 : (n + 2) / 2 < n + 2 := by omega
      have h2 : n + 2 - (n + 2) / 2 < n + 2 := by omega
      have hle1 : (n + 2) / 2 ≤ xs.length := by omega
      have ⟨hw1, hl1⟩ := ih ((n + 2) / 2) h1 xs hle1
      have hlen1 : (BinTree.ofListAux ((n + 2) / 2) xs).1.toList.length = (n + 2) / 2 :=
        BinTree.checkWf_length hw1
      have hle2 : n + 2 - (n + 2) / 2 ≤ (BinTree.ofListAux ((n + 2) / 2) xs).2.length := by
        have hlen := congrArg List.length hl1
        simp only [List.length_append, hlen1] at hlen
        omega
      have ⟨hw2, hl2⟩ := ih (n + 2 - (n + 2) / 2) h2 (BinTree.ofListAux ((n + 2) / 2) xs).2 hle2
      refine ⟨?_, ?_⟩
      · simp only [BinTree.checkWf, hw1, hw2, beq_self_eq_true, ↓reduceIte]
        congr 1; omega
      · simp only [BinTree.toList, List.append_assoc, hl2, hl1]

theorem BinTree.ofList_getD {α : Type} (xs : List α) (i : ℕ) (d : α) :
    (BinTree.ofList xs).getD i d = xs.getD i d := by
  have ⟨hw, hcat⟩ := BinTree.ofListAux_spec xs.length xs (Nat.le_refl _)
  have hlen : (BinTree.ofListAux xs.length xs).1.toList.length = xs.length := BinTree.checkWf_length hw
  have hrem : (BinTree.ofListAux xs.length xs).2 = [] := by
    have h := congrArg List.length hcat
    simp only [List.length_append, hlen] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hto : (BinTree.ofListAux xs.length xs).1.toList = xs := by
    rw [hrem, List.append_nil] at hcat
    exact hcat
  unfold BinTree.ofList
  rw [BinTree.getD_eq_toList_getD hw, hto]

/-- Lockstep `O(n)` zip-sum over two lists. -/
def sumZipFast {α β : Type} (f : α → β → ℚ) : List α → List β → ℚ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => f a b + sumZipFast f as bs

/-- Lockstep `O(n)` zip-predicate over two lists of equal length. -/
def allZipFast {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && allZipFast p as bs
  | _, _ => false

/-- Indexed `O(n)` predicate over a list. -/
def allIdxFast {α : Type} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | i, a :: as => p i a && allIdxFast p (i + 1) as

private theorem sumZipFast_eq_range {α β : Type} (f : α → β → ℚ) (da : α) (db : β) :
    ∀ (as : List α) (bs : List β) (n : ℕ), as.length = n → bs.length = n →
      ((List.range n).map fun i => f (as.getD i da) (bs.getD i db)).sum = sumZipFast f as bs
  | [], [], 0, _, _ => rfl
  | a :: as, b :: bs, n + 1, ha, hb => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, sumZipFast, Function.comp_def, List.getD_cons_succ]
      congr 1
      exact sumZipFast_eq_range f da db as bs n ha hb
  | [], _ :: _, _, ha, hb => by simp at ha hb; omega
  | _ :: _, [], _, ha, hb => by simp at ha hb; omega
  | [], [], _ + 1, ha, _ => by simp at ha
  | _ :: _, _ :: _, 0, ha, _ => by simp at ha

private theorem sumZipFast_le_of_nonneg {f g : ℚ → ℚ → ℚ}
    (hfg : ∀ p h, 0 ≤ p → f p h ≤ g p h) :
    ∀ (ps hs : List ℚ), ps.all (fun p => decide (0 ≤ p)) = true →
      sumZipFast f ps hs ≤ sumZipFast g ps hs
  | [], _, _ => le_rfl
  | _ :: _, [], _ => le_rfl
  | p :: ps, h :: hs, hp => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact add_le_add (hfg p h hp.1) (sumZipFast_le_of_nonneg hfg ps hs hp.2)

private theorem allZipFast_length {α β : Type} {p : α → β → Bool} :
    ∀ {as : List α} {bs : List β}, allZipFast p as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [allZipFast, Bool.and_eq_true] at h
      simp [allZipFast_length h.2]
  | [], _ :: _, h => by simp [allZipFast] at h
  | _ :: _, [], h => by simp [allZipFast] at h

private theorem allZipFast_getD {α β : Type} {p : α → β → Bool} (da : α) (db : β) :
    ∀ {as : List α} {bs : List β}, allZipFast p as bs = true →
      ∀ i, i < as.length → p (as.getD i da) (bs.getD i db) = true
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _ => by
      simp only [allZipFast, Bool.and_eq_true] at h
      exact h.1
  | _ :: as, _ :: bs, h, i + 1, hi => by
      simp only [allZipFast, Bool.and_eq_true] at h
      exact allZipFast_getD da db h.2 i (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, h, _, _ => by simp [allZipFast] at h
  | _ :: _, [], h, _, _ => by simp [allZipFast] at h

private theorem allIdxFast_eq_range {α : Type} (p : ℕ → α → Bool) (d : α) :
    ∀ (k : ℕ) (xs : List α),
      allIdxFast p k xs = (List.range xs.length).all (fun i => p (k + i) (xs.getD i d))
  | _, [] => rfl
  | k, x :: xs => by
      simp only [allIdxFast, List.length_cons, List.range_succ_eq_map, List.all_cons,
        List.all_map, List.getD_cons_zero, Nat.add_zero]
      congr 1
      rw [allIdxFast_eq_range p d (k + 1) xs]
      congr 1; funext i
      simp only [Function.comp_def, List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 i]

private theorem list_all_eq_range_getD {α : Type} (p : α → Bool) (d : α) :
    ∀ (xs : List α), xs.all p = (List.range xs.length).all (fun i => p (xs.getD i d))
  | [] => rfl
  | x :: xs => by
      simp only [List.all_cons, List.length_cons, List.range_succ_eq_map, List.all_map,
        List.getD_cons_zero]
      congr 1
      rw [list_all_eq_range_getD p d xs]
      rfl

/-- Precomputed summary tables for `O(n)` / `O(log n)` kernel verification of intervals. -/
structure UnifiedFastAux where
  nCellsE : ℕ
  nCellsD : ℕ
  dcLen : ℕ
  excVals : List (ℚ × List ℚ)
  nearSums : List (ℚ × ℚ)
  p1Sums : List (ℚ × ℚ)
  covInfo : List (ℚ × ℚ × ℚ)
  rGrid : List ℚ
  dcTree : BinTree (ℕ × ℕ × ℚ)

def checkCovInfo (D H b k a : ℕ) (envE : PoisEnvCert) :
    List ℚ → List UCell → List (ℚ × ℚ × ℚ) → Bool
  | [], [], [] => true
  | p :: ps, c :: cs, (p', m', v') :: rest =>
      decide (p' = p) &&
      decide (m' = cellMeanHi D H b k a 0 envE c) &&
      decide (v' = cellVarHi D H b k a 0 envE c) &&
      checkCovInfo D H b k a envE ps cs rest
  | _, _, _ => false

private theorem checkCovInfo_sum_eq {D H b k a : ℕ} {envE : PoisEnvCert}
    (f : ℚ → ℚ → ℚ → ℚ) :
    ∀ (ps : List ℚ) (cs : List UCell) (info : List (ℚ × ℚ × ℚ)),
      checkCovInfo D H b k a envE ps cs info = true →
      ((List.range cs.length).map fun i =>
        let p := ps.getD i 0
        let c := cs.getD i defUCell
        f p (cellMeanHi D H b k a 0 envE c) (cellVarHi D H b k a 0 envE c)).sum =
      (info.map fun (p, m, v) => f p m v).sum
  | [], [], [], _ => rfl
  | p :: ps, c :: cs, (p', m', v') :: rest, h => by
      simp only [checkCovInfo, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hrest⟩
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
      congr 1
      exact checkCovInfo_sum_eq f ps cs rest hrest
  | [], _ :: _, _, h => by simp [checkCovInfo] at h
  | _ :: _, [], _, h => by simp [checkCovInfo] at h
  | _ :: _, _ :: _, [], h => by simp [checkCovInfo] at h
  | [], [], _ :: _, h => by simp [checkCovInfo] at h

/-- One-time `O(n)` check verifying that `aux` faithfully summarizes `envE`, `envD`, tables, and `deltaCands`. -/
def checkFastAux (D H b k a : ℕ) (envE envD : PoisEnvCert)
    (excTabs nearTabs p1Tabs : List HingeTableCert)
    (deltaCands : List DeltaCandCert) (aux : UnifiedFastAux) : Bool :=
  decide (aux.nCellsE = envE.cells.length) &&
  decide (aux.nCellsD = envD.cells.length) &&
  decide (aux.dcLen = deltaCands.length) &&
  decide (envE.cellP.length = envE.cells.length) &&
  envE.cellP.all (fun p => decide (0 ≤ p)) &&
  decide (envE.tail < 1) &&
  decide (envD.cellPLo.length = envD.cells.length) &&
  allZipFast (fun (thr, hs) tab =>
    decide (thr = tab.thr) &&
    decide (hs.length = envE.cells.length) &&
    allZipFast (fun h ch => decide (h = ch.val)) hs tab.certs) aux.excVals excTabs &&
  allZipFast (fun (thr, s) tab =>
    decide (thr = tab.thr) &&
    decide (tab.certs.length = envE.cells.length) &&
    decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.nearSums nearTabs &&
  allZipFast (fun (thr, s) tab =>
    decide (thr = tab.thr) &&
    decide (tab.certs.length = envE.cells.length) &&
    decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.p1Sums p1Tabs &&
  checkCovInfo D H b k a envE envE.cellP envE.cells aux.covInfo &&
  (match aux.dcTree.checkWf with
   | some n => decide (n = deltaCands.length)
   | none => false) &&
  allZipFast (fun (cid, rIdx, keep) dc =>
    decide (cid = dc.cellIdx) &&
    decide (rIdx < aux.rGrid.length) &&
    decide (aux.rGrid.getD rIdx 0 = dc.rEff) &&
    decide (keep = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) aux.dcTree.toList deltaCands

/-- `O(|chs| · log |deltaCands|)` staircase evaluator using `dcTree` and per-interval `expTree`. -/
def staircaseValFast (dcTree : BinTree (ℕ × ℕ × ℚ)) (expTree : BinTree ℚ) (prevExp : ℚ) : List ℕ → ℚ
  | [] => 0
  | j :: rest =>
      let (_, rIdx, keep) := dcTree.getD j (0, 0, 0)
      let expF := expTree.getD rIdx 0
      let step := if prevExp ≤ expF then expF - prevExp else 0
      step * keep + staircaseValFast dcTree expTree (if prevExp ≤ expF then expF else prevExp) rest

/-- Fast interval checker (`O(cells + |rGrid| + choices · log |deltaCands|)`). -/
def checkIntervalFast (D v H b k a N : ℕ) (envE envD : PoisEnvCert)
    (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (iv : IntervalCert) : Bool :=
  let S : ℚ := (2 : ℚ) ^ D
  let uLo : ℚ := (iv.xLo : ℚ) / S
  let uHi : ℚ := (iv.xHi : ℚ) / S
  let Mscan := scanMb H b
  let lmaxHi := lmaxB H b iv.xHi
  let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  let xlw := (iv.xHi : ℚ) * lwHi
  let rTilt : ℕ := binTilt D iv.xHi
  let binE := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1)
  let binD := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envD.kMax + 1)
  let (bStar, excHs) := aux.excVals.getD iv.excIdx (0, [])
  let cStar := bStar / (1 - bStar / S) - 1
  let bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
  -- Upper-bounding `excCells` in `O(n)`: skip `expUp` when `lin ≤ 2^(-32)` (`min(lin, expB) ≤ lin`).
  let excCells := sumZipFast (fun p h =>
    let a0 := h / (S - bStar)
    let lin := (iv.xLo : ℚ) * a0
    let term :=
      if lin ≤ 1 / (2 : ℚ) ^ 32 then lin
      else
        let expB := if lin / (1 - a0) < 16 then
            1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
        if lin ≤ expB then lin else expB
    p * term) envE.cellP excHs
  let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  let excN6 : ℚ := excN6Val D H b k a iv.xLo bStar bLoUb uLo binE exactN6
  let excRat := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo) + excN6
  let lossRat := (1 - iv.bLo) / (2 * uLo)
  let meanP_mul := envE.meanPTot / (1 - envE.tail) + S * binE
  let gNewRat := (lwHi / 2) * (meanP_mul * (1 + (if iv.useBellman then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)))
  let price2Rat := (uHi * lwHi / 2) * meanP_mul
  let pfLo := 1 - 1 / (S - (iv.xHi : ℚ))
  let wMinArg := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  let wMinLo := 1 / expUp wMinArg 10 64
  let covAQ : ℚ := (N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
  let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)
  let l1Q : ℚ := covAQ + uHi * c1Q
  let okCommon :=
    decide (1 ≤ iv.xLo) &&
    decide (iv.xLo ≤ iv.xHi) &&
    decide (2 * iv.xHi < 2 ^ D) &&
    decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
    decide (((rTilt - 1 : ℕ) : ℚ) * xlw < 4096) &&
    decide (wMinArg < 16) &&
    decide (iv.excIdx < aux.excVals.length) &&
    decide (0 ≤ bStar) && decide (bStar < S) &&
    decide (0 ≤ cStar) && decide (uLo * cStar < 16) &&
    (decide (cStar ≤ 1) || decide ((1 - uLo) * expUp (uLo * cStar) 14 64 ≤ 1)) &&
    decide (0 ≤ bLoUb) &&
    decide (0 ≤ iv.bLo) &&
    (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
      (decide ((iv.xLo : ℚ) / (S - 1) < 16) &&
       decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
    decide (0 ≤ iv.bHi) &&
    (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
      (decide ((iv.xHi : ℚ) / (S - 1) < 16) &&
       decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
    excHs.all (fun h => decide (h < S - bStar)) &&
    okExactN6 D H k a bStar S exactN6
  let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
  if !iv.useBellman then
    okCommon &&
    decide (lossRat + excRat + gNewRat ≤ targetRat)
  else
    let (nearThr, nearCells) := aux.nearSums.getD iv.nearIdx (0, 0)
    let (p1ThrRaw, p1Cells) := aux.p1Sums.getD iv.p1Idx (0, 0)
    let useTabs := decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
      decide (nearThr = p1ThrRaw)
    let p1Thr := if useTabs then p1ThrRaw else 0
    let p1Hinge := if useTabs then (nearCells + envE.restP) / (1 - envE.tail) + S * binE else meanP_mul
    let p1Prob := if useTabs then (p1Cells + envE.restProb) / (1 - envE.tail) + binE else 1
    let covCells := (aux.covInfo.map fun (p, m, v) =>
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    let covRat := ((covCells + envE.restProb) / (1 - envE.tail) + binE) / 2
    let ccArg := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo := 1 / expUp ccArg 10 64
    let dcap := iv.bHi / 1561
    let sCap := iv.rCap * iv.bHi
    let hRat := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    let rOkTree := BinTree.ofList (aux.rGrid.map fun r => decide (r ≤ iv.rCap))
    let okCands :=
      decide (iv.candChoices.length = aux.nCellsD) &&
      allIdxFast (fun i chs =>
        chs.all fun j =>
          let (cid, rIdx, _) := aux.dcTree.getD j (0, 0, 0)
          decide (j < aux.dcLen) && decide (cid = i) && rOkTree.getD rIdx false)
        0 iv.candChoices
    let uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    let expTree := BinTree.ofList (aux.rGrid.map fun r => 1 - 1 / expLow (uHi1 * (1561 * r)) iv.jDel 64)
    let dlbPois := sumZipFast (fun p chs =>
      p * (iv.bHi / 1561) * staircaseValFast aux.dcTree expTree 0 chs) envD.cellPLo iv.candChoices
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
    let dlbRat : ℚ :=
      if iv.useMulDelta then
        dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else
        dlbPosRat - dcapRatHi * (envD.tail + binD)
    let nearDropRat := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    okCommon &&
    decide (2 ≤ iv.xLo) &&
    decide (0 < iv.bHi) &&
    decide (0 ≤ iv.rCap) && decide (iv.rCap ≤ 1) &&
    decide (ccArg < 16) &&
    decide (sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi) &&
    decide (sCap + 3 * dcap ≤ pfLo * ccLo * iv.bHi) &&
    decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi) &&
    decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap + wMinLo * pfLo * (3 * uHi) ≤ wMinLo * pfLo) &&
    decide (l1Q + uHi * p1Thr ≤ wMinLo * pfLo * iv.bHi) &&
    decide (l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo) &&
    okCands &&
    decide (0 ≤ dlbRat) &&
    decide (lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat)

private theorem staircaseValFast_eq {rGrid : List ℚ} {dcTree : BinTree (ℕ × ℕ × ℚ)}
    {deltaCands : List DeltaCandCert} {uHi1 : ℚ} {jDel : ℕ}
    (hwf : dcTree.checkWf = some deltaCands.length)
    (hdc : allZipFast (fun (cid, rIdx, keep) dc =>
      decide (cid = dc.cellIdx) &&
      decide (rIdx < rGrid.length) &&
      decide (rGrid.getD rIdx 0 = dc.rEff) &&
      decide (keep = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) dcTree.toList deltaCands = true)
    (prevExp : ℚ) (chs : List ℕ)
    (hchs : chs.all (fun j => decide (j < deltaCands.length)) = true) :
    staircaseValFast dcTree
      (BinTree.ofList (rGrid.map fun r => 1 - 1 / expLow (uHi1 * (1561 * r)) jDel 64))
      prevExp chs =
    staircaseVal uHi1 jDel deltaCands prevExp chs := by
  induction chs generalizing prevExp with
  | nil => rfl
  | cons j rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hchs
      rcases hchs with ⟨hj, hrest⟩
      have hlen : dcTree.toList.length = deltaCands.length := BinTree.checkWf_length hwf
      have hget := allZipFast_getD (0, 0, 0) ⟨0, 0, defChernoff⟩ hdc j (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
      have htree : dcTree.getD j (0, 0, 0) = dcTree.toList.getD j (0, 0, 0) :=
        BinTree.getD_eq_toList_getD hwf j (0, 0, 0)
      rcases hget with ⟨⟨⟨_, hrIdx⟩, hrEff⟩, hkeep⟩
      have hexp :
          (BinTree.ofList (rGrid.map fun r => 1 - 1 / expLow (uHi1 * (1561 * r)) jDel 64)).getD
            (dcTree.toList.getD j (0, 0, 0)).2.1 0 =
          1 - 1 / expLow (uHi1 * (1561 * (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff)) jDel 64 := by
        rw [BinTree.ofList_getD, list_getD_map_of_lt _ rGrid _ 0 0 hrIdx, hrEff]
      simp only [staircaseValFast, staircaseVal, htree, hexp, hkeep]
      congr 1
      exact ih _ hrest

private theorem min_le_cut (a b c : ℚ) :
    (if a ≤ b then a else b) ≤ (if a ≤ c then a else if a ≤ b then a else b) := by
  by_cases h1 : a ≤ c
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a ≤ b
    · simp [h2]
    · simp [h2, le_of_not_ge h2]
  · simp [h1]

theorem checkInterval_of_fast {D v H b k a N : ℕ} {envE envD : PoisEnvCert}
    {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux}
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (iv : IntervalCert)
    (hfast : checkIntervalFast D v H b k a N envE envD exactN6 aux iv = true) :
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true := by
  -- Unpack `checkFastAux`
  simp only [checkFastAux, Bool.and_eq_true, decide_eq_true_eq] at haux
  rcases haux with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnCellsE, hnCellsD⟩, hdcLen⟩, hcellPE⟩, hcellPNonneg⟩, htailE⟩,
    hcellPD⟩, hexcZip⟩, hnearZip⟩, hp1Zip⟩, hcovInfo⟩, hwfOpt⟩, hdcZip⟩
  cases hwf : aux.dcTree.checkWf with
  | none => simp [hwf] at hwfOpt
  | some nDC =>
    simp only [hwf, decide_eq_true_eq] at hwfOpt
    subst hwfOpt
    have hExcLen : aux.excVals.length = excTabs.length := allZipFast_length hexcZip
    have hNearLen : aux.nearSums.length = nearTabs.length := allZipFast_length hnearZip
    have hP1Len : aux.p1Sums.length = p1Tabs.length := allZipFast_length hp1Zip
    have hDCLenTree : aux.dcTree.toList.length = deltaCands.length := BinTree.checkWf_length hwf
    -- Unfold both `checkIntervalFast` and `checkInterval`
    unfold checkIntervalFast at hfast
    unfold checkInterval
    -- Extract `okCommon` from `hfast` regardless of `iv.useBellman`
    have hokFast :
        (decide (1 ≤ iv.xLo) &&
        decide (iv.xLo ≤ iv.xHi) &&
        decide (2 * iv.xHi < 2 ^ D) &&
        decide (iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
        decide (((binTilt D iv.xHi - 1 : ℕ) : ℚ) * ((iv.xHi : ℚ) * ((2 * (scanMb H b : ℚ) - 1) / ((scanMb H b : ℚ) * ((2 : ℚ) ^ D - ((iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi : ℕ) : ℚ))))) < 4096) &&
        decide ((2 * (iv.xHi : ℚ)) / ((2 : ℚ) ^ D - (iv.xHi : ℚ) - 1) < 16) &&
        decide (iv.excIdx < aux.excVals.length) &&
        decide (0 ≤ (aux.excVals.getD iv.excIdx (0, [])).1) &&
        decide ((aux.excVals.getD iv.excIdx (0, [])).1 < (2 : ℚ) ^ D) &&
        decide (0 ≤ (aux.excVals.getD iv.excIdx (0, [])).1 / (1 - (aux.excVals.getD iv.excIdx (0, [])).1 / (2 : ℚ) ^ D) - 1) &&
        decide ((iv.xLo : ℚ) / (2 : ℚ) ^ D * ((aux.excVals.getD iv.excIdx (0, [])).1 / (1 - (aux.excVals.getD iv.excIdx (0, [])).1 / (2 : ℚ) ^ D) - 1) < 16) &&
        (decide ((aux.excVals.getD iv.excIdx (0, [])).1 / (1 - (aux.excVals.getD iv.excIdx (0, [])).1 / (2 : ℚ) ^ D) - 1 ≤ 1) ||
          decide ((1 - (iv.xLo : ℚ) / (2 : ℚ) ^ D) * expUp ((iv.xLo : ℚ) / (2 : ℚ) ^ D * ((aux.excVals.getD iv.excIdx (0, [])).1 / (1 - (aux.excVals.getD iv.excIdx (0, [])).1 / (2 : ℚ) ^ D) - 1)) 14 64 ≤ 1)) &&
        decide (0 ≤ (1 - (iv.xLo : ℚ) / (2 : ℚ) ^ D) / expLow ((iv.xLo : ℚ) / (2 : ℚ) ^ D) 16 64) &&
        decide (0 ≤ iv.bLo) &&
        (decide (iv.bLo ≤ (1 - (iv.xLo : ℚ) / (2 : ℚ) ^ D) * (1 - (iv.xLo : ℚ) / (2 : ℚ) ^ D)) ||
          (decide ((iv.xLo : ℚ) / ((2 : ℚ) ^ D - 1) < 16) &&
           decide (iv.bLo * expUp ((iv.xLo : ℚ) / ((2 : ℚ) ^ D - 1)) 14 64 ≤ 1 - (iv.xLo : ℚ) / (2 : ℚ) ^ D))) &&
        decide (0 ≤ iv.bHi) &&
        (decide (iv.bHi ≤ (1 - 1 / (2 : ℚ) ^ D) * (1 - (iv.xHi : ℚ) / (2 : ℚ) ^ D) * (1 - (iv.xHi : ℚ) / (2 : ℚ) ^ D)) ||
          (decide ((iv.xHi : ℚ) / ((2 : ℚ) ^ D - 1) < 16) &&
           decide (iv.bHi * expUp ((iv.xHi : ℚ) / ((2 : ℚ) ^ D - 1)) 14 64 ≤ (1 - 1 / (2 : ℚ) ^ D) * (1 - (iv.xHi : ℚ) / (2 : ℚ) ^ D)))) &&
        (aux.excVals.getD iv.excIdx (0, [])).2.all (fun h => decide (h < (2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1)) &&
        okExactN6 D H k a (aux.excVals.getD iv.excIdx (0, [])).1 ((2 : ℚ) ^ D) exactN6) = true := by
      cases hb : iv.useBellman
      · simp only [hb, Bool.not_false, ↓reduceIte] at hfast
        exact (Bool.and_eq_true _ _ |>.mp hfast).1
      · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfast
        have h := hfast
        repeat (first | exact h | (have h := (Bool.and_eq_true _ _ |>.mp h).1))
    -- From `hokFast`, extract `1 ≤ iv.xLo`, `iv.excIdx < aux.excVals.length`, `0 ≤ bLoUb`
    have hExcIdx : iv.excIdx < aux.excVals.length := by
      have h := hokFast
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hxLoPos : 1 ≤ iv.xLo := by
      have h := hokFast
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hbLoUbNonneg : 0 ≤ (1 - (iv.xLo : ℚ) / (2 : ℚ) ^ D) / expLow ((iv.xLo : ℚ) / (2 : ℚ) ^ D) 16 64 := by
      have h := hokFast
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.2
    -- Match `excVals[iv.excIdx]` with `excTabs[iv.excIdx]`
    have hExcEntry := allZipFast_getD (0, []) ⟨0, []⟩ hexcZip iv.excIdx hExcIdx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hExcEntry
    rcases hExcEntry with ⟨⟨hbStarEq, hexcHsLen⟩, hexcHsZip⟩
    have hExcValGet : ∀ i < envE.cells.length,
        (aux.excVals.getD iv.excIdx (0, [])).2.getD i 0 =
        ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val := fun i hi => by
      have h := allZipFast_getD 0 defChernoff hexcHsZip i (by omega)
      simp only [decide_eq_true_eq] at h
      exact h
    -- Relate `excHs.all ...` to `(List.range envE.cells.length).all ...`
    have hExcAllEq :
        (aux.excVals.getD iv.excIdx (0, [])).2.all
          (fun h => decide (h < (2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1)) =
        ((List.range envE.cells.length).all fun i =>
          decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val <
            (2 : ℚ) ^ D - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)) := by
      rw [list_all_eq_range_getD _ 0, hexcHsLen]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      constructor
      · intro h i hi
        rw [← hExcValGet i hi, ← hbStarEq]
        exact h i hi
      · intro h i hi
        rw [hExcValGet i hi, hbStarEq]
        exact h i hi
    -- Prove `excCells_orig ≤ excCells_fast`
    set S : ℚ := (2 : ℚ) ^ D
    set uLo : ℚ := (iv.xLo : ℚ) / S
    set bStar : ℚ := (excTabs.getD iv.excIdx ⟨0, []⟩).thr
    set excHs : List ℚ := (aux.excVals.getD iv.excIdx (0, [])).2
    have hExcCellsLe :
        ((List.range envE.cells.length).map fun i =>
          let p := envE.cellP.getD i 0
          let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
          let a0 := h / (S - bStar)
          let lin := (iv.xLo : ℚ) * a0
          let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
              1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
          p * (if lin ≤ expB then lin else expB)).sum ≤
        sumZipFast (fun p h =>
          let a0 := h / (S - bStar)
          let lin := (iv.xLo : ℚ) * a0
          let term :=
            if lin ≤ 1 / (2 : ℚ) ^ 32 then lin
            else
              let expB := if lin / (1 - a0) < 16 then
                  1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
              if lin ≤ expB then lin else expB
          p * term) envE.cellP excHs := by
      let fOrig : ℚ → ℚ → ℚ := fun p h =>
        let a0 := h / (S - bStar)
        let lin := (iv.xLo : ℚ) * a0
        let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
            1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
        p * (if lin ≤ expB then lin else expB)
      have hmapEq :
          ((List.range envE.cells.length).map fun i =>
            let p := envE.cellP.getD i 0
            let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
            let a0 := h / (S - bStar)
            let lin := (iv.xLo : ℚ) * a0
            let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
                1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
            p * (if lin ≤ expB then lin else expB)) =
          ((List.range envE.cells.length).map fun i =>
            fOrig (envE.cellP.getD i 0) (excHs.getD i 0)) := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        dsimp only [fOrig]
        rw [hExcValGet i hi]
      rw [hmapEq, sumZipFast_eq_range fOrig 0 0 envE.cellP excHs envE.cells.length hcellPE hexcHsLen]
      apply sumZipFast_le_of_nonneg _ envE.cellP excHs hcellPNonneg
      intro p h hp
      dsimp only [fOrig]
      exact mul_le_mul_of_nonneg_left (min_le_cut _ _ _) hp
    -- Lift `excCells_orig ≤ excCells_fast` to `excRat_orig ≤ excRat_fast`
    have huLoPos : (0 : ℚ) < 2 * uLo := by
      have hSpos : (0 : ℚ) < S := pow_pos (by norm_num) D
      have hxpos : (0 : ℚ) < (iv.xLo : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hxLoPos
      exact mul_pos (by norm_num) (div_pos hxpos hSpos)
    have hTailPos : (0 : ℚ) < 1 - envE.tail := sub_pos.mpr htailE
    have hExcRatLe :
        ∀ (excRest binE excN6 : ℚ),
        (((1 - uLo) / expLow uLo 16 64 *
          ((List.range envE.cells.length).map fun i =>
            let p := envE.cellP.getD i 0
            let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
            let a0 := h / (S - bStar)
            let lin := (iv.xLo : ℚ) * a0
            let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
                1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
            p * (if lin ≤ expB then lin else expB)).sum + excRest) / (1 - envE.tail) + binE) / (2 * uLo) + excN6 ≤
        (((1 - uLo) / expLow uLo 16 64 *
          sumZipFast (fun p h =>
            let a0 := h / (S - bStar)
            let lin := (iv.xLo : ℚ) * a0
            let term :=
              if lin ≤ 1 / (2 : ℚ) ^ 32 then lin
              else
                let expB := if lin / (1 - a0) < 16 then
                    1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
                if lin ≤ expB then lin else expB
            p * term) envE.cellP excHs + excRest) / (1 - envE.tail) + binE) / (2 * uLo) + excN6 := by
      intro excRest binE excN6
      refine add_le_add (div_le_div_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hExcCellsLe hbLoUbNonneg) le_rfl)
          (le_of_lt hTailPos)) le_rfl)
        (le_of_lt huLoPos)) le_rfl
    -- Build `okCommon` of `checkInterval` from `hokFast`
    have hokOrig :
        (decide (1 ≤ iv.xLo) &&
        decide (iv.xLo ≤ iv.xHi) &&
        decide (2 * iv.xHi < 2 ^ D) &&
        decide (iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
        decide (((binTilt D iv.xHi - 1 : ℕ) : ℚ) * ((iv.xHi : ℚ) * ((2 * (scanMb H b : ℚ) - 1) / ((scanMb H b : ℚ) * (S - ((iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi : ℕ) : ℚ))))) < 4096) &&
        decide ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1) < 16) &&
        decide (iv.excIdx < excTabs.length) &&
        decide (0 ≤ bStar) && decide (bStar < S) &&
        decide (0 ≤ bStar / (1 - bStar / S) - 1) && decide (uLo * (bStar / (1 - bStar / S) - 1) < 16) &&
        (decide (bStar / (1 - bStar / S) - 1 ≤ 1) || decide ((1 - uLo) * expUp (uLo * (bStar / (1 - bStar / S) - 1)) 14 64 ≤ 1)) &&
        decide (0 ≤ iv.bLo) &&
        (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
          (decide ((iv.xLo : ℚ) / (S - 1) < 16) &&
           decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
        decide (0 ≤ iv.bHi) &&
        (decide (iv.bHi ≤ (1 - 1 / S) * (1 - (iv.xHi : ℚ) / S) * (1 - (iv.xHi : ℚ) / S)) ||
          (decide ((iv.xHi : ℚ) / (S - 1) < 16) &&
           decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - (iv.xHi : ℚ) / S)))) &&
        ((List.range envE.cells.length).all fun i =>
          decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val < S - bStar)) &&
        okExactN6 D H k a bStar S exactN6) = true := by
      rw [← hExcAllEq, ← hExcLen]
      have h := hokFast
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, _hbLoUb⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      simp only [hbStarEq] at h1 h7
      exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    -- Now split on `iv.useBellman`
    cases hbell : iv.useBellman
    · simp only [hbell, Bool.not_false, ↓reduceIte] at hfast ⊢
      rw [Bool.and_eq_true] at hfast ⊢
      refine ⟨hokOrig, ?_⟩
      have h2 := decide_eq_true_eq.mp hfast.2
      simp only [hbStarEq] at h2
      exact decide_eq_true (le_trans (add_le_add (add_le_add le_rfl (hExcRatLe _ _ _)) le_rfl) h2)
    · simp only [hbell, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfast ⊢
      -- Peel off the 14 outer `&&` conjunctions without expanding `okCommon`
      have h14 := Bool.and_eq_true _ _ |>.mp hfast
      have h13 := Bool.and_eq_true _ _ |>.mp h14.1
      have h12 := Bool.and_eq_true _ _ |>.mp h13.1
      have h11 := Bool.and_eq_true _ _ |>.mp h12.1
      have h10 := Bool.and_eq_true _ _ |>.mp h11.1
      have h9 := Bool.and_eq_true _ _ |>.mp h10.1
      have h8 := Bool.and_eq_true _ _ |>.mp h9.1
      have h7 := Bool.and_eq_true _ _ |>.mp h8.1
      have h6 := Bool.and_eq_true _ _ |>.mp h7.1
      have h5 := Bool.and_eq_true _ _ |>.mp h6.1
      have h4 := Bool.and_eq_true _ _ |>.mp h5.1
      have h3 := Bool.and_eq_true _ _ |>.mp h4.1
      have h2 := Bool.and_eq_true _ _ |>.mp h3.1
      have h1 := Bool.and_eq_true _ _ |>.mp h2.1
      have hokCandsF := h12.2
      have hdlb0 := h13.2
      have htotF := decide_eq_true_eq.mp h14.2
      have hh3 := h10.2
      have hh4 := h11.2
      simp only [hbStarEq] at htotF
      -- Match `nearSums` / `p1Sums` with `nearTabs` / `p1Tabs`
      have hUseTabsEq :
          (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
            decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1)) =
          (decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
            decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr)) := by
        rw [hNearLen, hP1Len]
        by_cases hn : iv.nearIdx < nearTabs.length
        · by_cases hp : iv.p1Idx < p1Tabs.length
          · have hne := allZipFast_getD (0, 0) ⟨0, []⟩ hnearZip iv.nearIdx (by omega)
            have hpe := allZipFast_getD (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hne hpe
            rw [hne.1.1, hpe.1.1]
          · simp [hn, hp]
        · simp [hn]
      have hp1ThrEq :
          (if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
              decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
           then (aux.p1Sums.getD iv.p1Idx (0, 0)).1 else 0) =
          (if (decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
              decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr))
           then (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr else 0) := by
        rw [hUseTabsEq]
        split_ifs with hu
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          have hpe := allZipFast_getD (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
          exact hpe.1.1
        · rfl
      have hNearHingeEq :
          ∀ (meanP_mul binE : ℚ),
          (if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
              decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
           then ((aux.nearSums.getD iv.nearIdx (0, 0)).2 + envE.restP) / (1 - envE.tail) + S * binE
           else meanP_mul) =
          (if (decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
              decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr))
           then (((List.range envE.cells.length).map fun i =>
             envE.cellP.getD i 0 * ((nearTabs.getD iv.nearIdx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
             envE.restP) / (1 - envE.tail) + S * binE
           else meanP_mul) := by
        intro meanP_mul binE
        rw [hUseTabsEq]
        split_ifs with hu
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          have hne := allZipFast_getD (0, 0) ⟨0, []⟩ hnearZip iv.nearIdx (by omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hne
          rw [hne.2, ← sumZipFast_eq_range (fun p (ch : ChernoffCert) => p * ch.val) 0 defChernoff
            envE.cellP (nearTabs.getD iv.nearIdx ⟨0, []⟩).certs envE.cells.length hcellPE hne.1.2]
        · rfl
      have hP1ProbEq :
          ∀ (binE : ℚ),
          (if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
              decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
           then ((aux.p1Sums.getD iv.p1Idx (0, 0)).2 + envE.restProb) / (1 - envE.tail) + binE
           else 1) =
          (if (decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
              decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr))
           then (((List.range envE.cells.length).map fun i =>
             envE.cellP.getD i 0 * ((p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
             envE.restProb) / (1 - envE.tail) + binE
           else 1) := by
        intro binE
        rw [hUseTabsEq]
        split_ifs with hu
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          have hpe := allZipFast_getD (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
          rw [hpe.2, ← sumZipFast_eq_range (fun p (ch : ChernoffCert) => p * ch.val) 0 defChernoff
            envE.cellP (p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs envE.cells.length hcellPE hpe.1.2]
        · rfl
      -- Match `covCells`
      have hCovCellsEq :
          ∀ (covAQ uHi c1Q : ℚ),
          (aux.covInfo.map fun (p, m, v) =>
            let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
            p * (if lin ≤ 1 then lin else 1)).sum =
          ((List.range envE.cells.length).map fun i =>
            let p := envE.cellP.getD i 0
            let c := envE.cells.getD i defUCell
            let m := cellMeanHi D H b k a 0 envE c
            let v := cellVarHi D H b k a 0 envE c
            let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
            p * (if lin ≤ 1 then lin else 1)).sum := fun covAQ uHi c1Q =>
        (checkCovInfo_sum_eq (fun p m v =>
          let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
          p * (if lin ≤ 1 then lin else 1))
          envE.cellP envE.cells aux.covInfo hcovInfo).symm
      -- Match `okCands` and `dlbPois`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hokCandsF
      rcases hokCandsF with ⟨hChLen, hAllIdxF⟩
      rw [hnCellsD] at hChLen
      rw [allIdxFast_eq_range _ [] 0 iv.candChoices, hChLen] at hAllIdxF
      have hAllIdxMem : ∀ i < envD.cells.length,
          ∀ j ∈ iv.candChoices.getD i [],
            j < deltaCands.length ∧
            (deltaCands.getD j ⟨0, 0, defChernoff⟩).cellIdx = i ∧
            (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff ≤ iv.rCap := by
        intro i hi j hj
        rw [List.all_eq_true] at hAllIdxF
        have hrow := hAllIdxF i (List.mem_range.mpr hi)
        rw [List.all_eq_true] at hrow
        have hjok := hrow j hj
        simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hjok
        rcases hjok with ⟨⟨hjlt, hcid⟩, hrok⟩
        rw [hdcLen] at hjlt
        have htree : aux.dcTree.getD j (0, 0, 0) = aux.dcTree.toList.getD j (0, 0, 0) :=
          BinTree.getD_eq_toList_getD hwf j (0, 0, 0)
        rw [htree] at hcid hrok
        have hget := allZipFast_getD (0, 0, 0) ⟨0, 0, defChernoff⟩ hdcZip j (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
        rcases hget with ⟨⟨⟨hcidEq, hrIdx⟩, hrEff⟩, _⟩
        rw [BinTree.ofList_getD, list_getD_map_of_lt _ aux.rGrid _ 0 false hrIdx, hrEff,
          decide_eq_true_eq] at hrok
        exact ⟨hjlt, by rw [← hcidEq, hcid], hrok⟩
      have hokCandsOrig :
          (decide (iv.candChoices.length = envD.cells.length) &&
           ((List.range envD.cells.length).all fun i =>
             (iv.candChoices.getD i []).all fun j =>
               let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
               decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap))) = true := by
        simp only [hChLen, decide_true, Bool.true_and, List.all_eq_true, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq]
        intro i hi j hj
        have ⟨h1, h2, h3⟩ := hAllIdxMem i hi j hj
        exact ⟨⟨h1, h2⟩, h3⟩
      have hDlbPoisEq :
          sumZipFast (fun p chs =>
            p * (iv.bHi / 1561) *
              staircaseValFast aux.dcTree
                (BinTree.ofList (aux.rGrid.map fun r => 1 - 1 / expLow (((iv.xHi - 1 : ℕ) : ℚ) / S * (1561 * r)) iv.jDel 64))
                0 chs) envD.cellPLo iv.candChoices =
          ((List.range envD.cells.length).map fun i =>
            envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
              staircaseVal (((iv.xHi - 1 : ℕ) : ℚ) / S) iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum := by
        rw [← sumZipFast_eq_range _ 0 [] envD.cellPLo iv.candChoices envD.cells.length hcellPD hChLen]
        congr 1
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        congr 1
        apply staircaseValFast_eq hwf hdcZip 0 (iv.candChoices.getD i [])
        rw [List.all_eq_true]
        intro j hj
        simp only [decide_eq_true_eq]
        exact (hAllIdxMem i hi j hj).1
      -- Combine every piece without `linarith` or expanding `okCommon`
      rw [hp1ThrEq] at hh3 hh4 htotF
      rw [hNearHingeEq, hP1ProbEq, hCovCellsEq, hDlbPoisEq] at htotF
      rw [hDlbPoisEq] at hdlb0
      refine Bool.and_eq_true _ _ |>.mpr ⟨
        Bool.and_eq_true _ _ |>.mpr ⟨
          Bool.and_eq_true _ _ |>.mpr ⟨
            Bool.and_eq_true _ _ |>.mpr ⟨
              Bool.and_eq_true _ _ |>.mpr ⟨
                Bool.and_eq_true _ _ |>.mpr ⟨
                  Bool.and_eq_true _ _ |>.mpr ⟨
                    Bool.and_eq_true _ _ |>.mpr ⟨
                      Bool.and_eq_true _ _ |>.mpr ⟨
                        Bool.and_eq_true _ _ |>.mpr ⟨
                          Bool.and_eq_true _ _ |>.mpr ⟨
                            Bool.and_eq_true _ _ |>.mpr ⟨
                              Bool.and_eq_true _ _ |>.mpr ⟨
                                Bool.and_eq_true _ _ |>.mpr ⟨hokOrig, h1.2⟩,
                                h2.2⟩, h3.2⟩, h4.2⟩, h5.2⟩, h6.2⟩, h7.2⟩, h8.2⟩, h9.2⟩, hh3⟩, hh4⟩,
            hokCandsOrig⟩, hdlb0⟩, ?_⟩
      exact decide_eq_true (le_trans
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add le_rfl (hExcRatLe _ _ _)) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) htotF)

theorem checkUnifiedCert_of_parts {D v H b k a N : ℕ} {cert : UnifiedCert}
    (hH : H ≤ D) (hk : 4 ≤ k) (hq : 1 ≤ cert.qCut)
    (hEnvE : checkPoisEnv D H b k a N cert.envExc = true)
    (hEnvD : checkPoisEnv D H b k a N cert.envDelta = true)
    (hN6 : (match cert.exactN6 with | none => true | some n6 => checkExactN6 D H b k a N cert.envExc.kMax n6) = true)
    (hExc : cert.excTabs.all (checkHingeTable D H b k a 0 cert.exactN6.isSome cert.envExc) = true)
    (hNear : cert.nearTabs.all (checkHingeTable D H b k a 0 false cert.envExc) = true)
    (hP1 : cert.p1Tabs.all (checkProbTable D H b k a 0 cert.envExc) = true)
    (hDC : cert.deltaCands.all (checkDeltaCand D H b k a cert.envDelta) = true)
    (hCov : checkIntervalsCover cert.qCut 1 cert.intervals = true)
    (hIvs : cert.intervals.all (checkInterval D v H b k a N cert.envExc cert.envDelta cert.exactN6
      cert.excTabs cert.nearTabs cert.p1Tabs cert.deltaCands) = true) :
    checkUnifiedCert D v H b k a N cert = true := by
  simp [checkUnifiedCert, hH, hk, hq, hEnvE, hEnvD, hN6, hExc, hNear, hP1, hDC, hCov, hIvs]

end leanSphincs.Security.Unified
