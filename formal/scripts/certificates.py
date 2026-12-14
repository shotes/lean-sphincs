#!/usr/bin/env python3
"""Generate the unified FORS lifetime certificates of leanSPHINCS:
  - Proof/Certificates/H30.lean
  - Proof/Certificates/H30/B30.lean and H30/B30/{UData,UEnv,UNear*,UP1_*,UExc*,UCands*,UIvs*,UCheck}.lean
  - Proof/Certificates/H30/B20.lean and H30/B20/{UData,UEnv,UNear*,UP1_*,UExc*,UCands*,UIvs*,UCheck,HeavyCoverData,HeavyCover}.lean
  - Proof/LifetimesH30.lean

Every certificate is verified in exact rational arithmetic (`fractions.Fraction`) mirroring
`Proof/Checkers/Unified.lean` (and `Proof/Checkers/Covers.lean` for the single `b = 20` tail heavy cover)
before emission, and re-checked by the Lean 4 kernel with `decide +kernel`.

Dependencies
------------
Python 3.12 or later (builtin `sum` on floats uses Neumaier summation) and `numpy` (used only by
`scripts/heavy_cover.py` for the single `b = 20` tail heavy cover; the unified Bellman generator itself uses
only the Python standard library).

Determinism
-----------
Floats choose certificate parameters (Chernoff exponents, cell thresholds, interval subdivisions, and heavy-cover
options), so all elementary float functions (`fexp`, `fexpm1`, `flog`, `flog1p`, `flog2`, `flgamma`, `fpow2`,
`fpowi`, `nelder_mead`) are implemented in `scripts/heavy_cover.py` using only IEEE-754 `+`, `-`, `*`, `/`,
`floor`, `frexp`, and `ldexp` (plus `math.sqrt`, `math.ceil`, `math.comb`, `math.isqrt`), avoiding platform-
dependent `libm` calls. Parallel workers execute pure tasks and write only the files in the generated manifest
(never deleting whole directories).

Usage
-----
    python3 scripts/certificates.py regen [ROOT] [--jobs N]
    python3 scripts/certificates.py probe <b> <N> [qCut] [d_exc] [d_del] [min_pcell]

`regen` rewrites every generated certificate file under `ROOT` (default: `formal/`), byte for byte identical
to the committed tree, overwriting only the files it emits. Then run `lake build` to have the kernel check
every certificate.

How the limits are searched (and what fails just above them)
------------------------------------------------------------
`PROFILES` pins two sufficient bounds. The generator uses separate tails for excess and delta,
a 32-fold binomial tilt, and adaptive subdivision near the binding budgets. The corresponding
next-integer probes are:

    python3 scripts/certificates.py probe 20 130643 361721655239398469010226459513012779533283098624 2.45 2.65 1e-10
    python3 scripts/certificates.py probe 30 33965737 730750818665451459101842416358141509827966271487 3.10 3.15 1e-10

A failed probe rules out only that search result, not another partition, another certificate
or a stronger proof. In particular it does not constitute an attack.
"""

import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache

assert sys.version_info >= (3, 12)      # builtin sum on floats uses Neumaier summation

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from heavy_cover import (
    fexp,
    fexpm1,
    flog,
    flog1p,
    flog2,
    flgamma,
    emit_heavy_cover,
)

# Pinned parameters for both profiles at 159 bits:
#   (b, N, qCut, d_exc, d_del, min_pcell, has_heavy_cover)
# Peak memory of the certificate modules: cells of a hinge table per declaration, intervals per declaration,
# interval declarations per module (`emit_unified_lean`).
HINGE_PARTS_CELLS = 21
IV_PER_DECL = 4
IV_DECLS_PER_MODULE = 5

PROFILES = (
    (30, 33981680, (1 << 159) - 1, 3.10, 3.15, 1e-10, False),
    (20, 130687, 361721655239398469010226459513012779533283098624, 2.45, 2.55, 1e-10, True),
)

# ---- Scheme constants (leanSPHINCS H=30) ----
D = 160
V = 40
NB = V * (V - 1) + 1
H = 30
K = 17
A = 10
TWO_A = 1 << A
S_INT = 1 << D
S_Q = Fraction(S_INT)
S_FLT = float(S_INT)
SCALE_INT = 1 << (D - H)
SCALE_Q = Fraction(SCALE_INT)
SCALE_FLT = float(SCALE_INT)
E_LOW_Q = Fraction(27182818283, 10 ** 10)


# ---- Exact bit-for-bit mirror of Proof/Checkers/Basic.lean + Options.lean + Unified.lean ----

def rdown(x: Fraction, P: int) -> Fraction:
    s = 1 << P
    return Fraction((x.numerator * s) // x.denominator, s)

def rup(x: Fraction, P: int) -> Fraction:
    s = 1 << P
    return Fraction(-((-x.numerator * s) // x.denominator), s)

def sq_up(P: int, s: int, x: Fraction) -> Fraction:
    for _ in range(s):
        x = rup(x * x, P)
    return x

def exp_up(u: Fraction, s: int, P: int = 64) -> Fraction:
    return sq_up(P, s, rup(Fraction(1, 1) / (Fraction(1, 1) - u / Fraction(1 << s)), P))

def exp_low(u: Fraction, J: int, P: int = 64) -> Fraction:
    t = Fraction(1, 1)
    acc = Fraction(0, 1)
    for j in range(J):
        acc += t
        t = rdown(t * u / Fraction(j + 1), P)
    return acc + t

def pow_up_go(P: int, bits: int, x: Fraction, e: int) -> Fraction:
    if bits == 0:
        return Fraction(1, 1)
    if e == 0:
        return Fraction(1, 1)
    h = pow_up_go(P, bits - 1, rup(x * x, P), e >> 1)
    return h if (e & 1) == 0 else rup(x * h, P)

def pow_lo_go(P: int, bits: int, x: Fraction, e: int) -> Fraction:
    if bits == 0:
        return Fraction(0, 1)
    if e == 0:
        return Fraction(1, 1)
    h = pow_lo_go(P, bits - 1, rdown(x * x, P), e >> 1)
    return h if (e & 1) == 0 else rdown(x * h, P)

def pow_up_q(P: int, x: Fraction, e: int) -> Fraction:
    return pow_up_go(P, 32, x, e)

def pow_lo_q(P: int, x: Fraction, e: int) -> Fraction:
    return pow_lo_go(P, 32, x, e)

def cdiv(a: int, b: int) -> int:
    return (a + b - 1) // b

def cdiv_z(x: int, y: int) -> int:
    return -((-x) // y)

def p1_n(a: int, n: int) -> int:
    A_ = 1 << a
    num = (1 << 128) * (A_ ** n - (A_ - 1) ** n)
    return cdiv(num, A_ ** n)

def z2_n(a: int, n: int) -> int:
    A_ = 1 << a
    return (A_ ** (n + 1) - 2 * A_ * ((A_ - 1) ** n) + ((A_ - 1) ** n) +
            (A_ - 1) * ((A_ - 2) ** n))

def p2_n(a: int, n: int) -> int:
    A_ = 1 << a
    return max(0, cdiv_z((1 << 128) * z2_n(a, n), A_ ** (n + 1)))

def p1_lo_q(a: int, n: int) -> Fraction:
    A_ = 1 << a
    num = ((1 << 64) * (A_ ** n - (A_ - 1) ** n)) // (A_ ** n)
    return Fraction(num, 1 << 64)

# Precompute exact rational moment tables for n = 0..45
P1_TAB = [Fraction(p1_n(A, n), 1 << 128) for n in range(46)]
P2_TAB = [Fraction(p2_n(A, n), 1 << 128) for n in range(46)]
P1_LO = [p1_lo_q(A, n) for n in range(46)]

YM1_HI = [rup((P1_TAB[n] ** K) * SCALE_Q, 64) for n in range(46)]
YM1_LO = [rdown((P1_LO[n] ** K) * SCALE_Q, 64) for n in range(46)]
YM2_HI = [rup((P2_TAB[n] ** K) * (SCALE_Q ** 2), 64) for n in range(46)]
YM_MAX = [rup((Fraction(n, TWO_A) ** K) * SCALE_Q, 64) for n in range(46)]

YN1_HI = [rup(Fraction(K) * (P1_TAB[n] ** (K - 1)) * SCALE_Q, 64) for n in range(46)]
YN1_LO = [rdown(Fraction(K) * (P1_LO[n] ** (K - 1)) * SCALE_Q, 64) for n in range(46)]
YN2_HI = [rup((Fraction(K) * (P2_TAB[n] ** (K - 1)) +
               Fraction(K * (K - 1)) * (P1_TAB[n] ** 2) * (P2_TAB[n] ** (K - 2))) * (SCALE_Q ** 2), 64)
          for n in range(46)]
YN_MAX = [rup(Fraction(K) * (Fraction(n, TWO_A) ** (K - 1)) * SCALE_Q, 64) for n in range(46)]

YZ1_HI = [YM1_HI[n] + YN1_HI[n] for n in range(46)]
YZ1_LO = [YM1_LO[n] + YN1_LO[n] for n in range(46)]
YZ2_HI = [rup(YM2_HI[n] + 2 * Fraction(K) * P1_TAB[n] * (P2_TAB[n] ** (K - 1)) * (SCALE_Q ** 2) + YN2_HI[n], 64)
          for n in range(46)]
YZ_MAX = [YM_MAX[n] + YN_MAX[n] for n in range(46)]

VAR_M1_HI = [YM1_HI, YN1_HI, YZ1_HI]
VAR_M1_LO = [YM1_LO, YN1_LO, YZ1_LO]
VAR_M2_HI = [YM2_HI, YN2_HI, YZ2_HI]
VAR_MAX_Q = [YM_MAX, YN_MAX, YZ_MAX]

VAR_M1_FLT = [[float(x) for x in t] for t in VAR_M1_HI]
VAR_M1_LO_FLT = [[float(x) for x in t] for t in VAR_M1_LO]
VAR_M2_FLT = [[float(x) for x in t] for t in VAR_M2_HI]
VAR_MAX_FLT = [[float(x) for x in t] for t in VAR_MAX_Q]

# Exact ClassLaw (T = 4) tables
def desc_fac(a: int, n: int) -> int:
    r = 1
    for i in range(n):
        r *= (a - i)
    return r

def law_wt(n: int, w: int, v: int) -> int:
    w0 = desc_fac(TWO_A, n)
    w1 = (n * (n - 1) // 2) * desc_fac(TWO_A, n - 1)
    w2 = (TWO_A ** n) - w0 - w1
    return math.comb(K, w) * math.comb(w, v) * (w2 ** v) * (w1 ** (w - v)) * (w0 ** (K - w))

def law_y(n: int, w: int, v: int) -> int:
    return (n ** (K - w)) * ((n - 1) ** (w - v)) * ((n - 2) ** v)

LAW_STATES_4 = [(w, v) for w in range(4) for v in range(w + 1)]
SC_LAW_Q = Fraction(SCALE_INT, TWO_A ** K)
SC_LAW_FLT = float(SC_LAW_Q)

LAW_POS_DATA = {}
LAW_NEG_DATA = {}
for _n in [4, 5, 6, 7, 8]:
    den_int = TWO_A ** (_n * K)
    wt_list = [(law_wt(_n, w, v), law_y(_n, w, v)) for w, v in LAW_STATES_4]
    mass = sum(wt for wt, _ in wt_list)
    rem = den_int - mass
    yT = law_y(_n, 4, 0)
    LAW_POS_DATA[_n] = (den_int, wt_list, rem, yT,
                        [(float(Fraction(wt, den_int)), y * SC_LAW_FLT) for wt, y in wt_list],
                        float(Fraction(rem, den_int)), yT * SC_LAW_FLT)
    wt0_list = [(law_wt(_n, w, 0), law_y(_n, w, 0)) for w in range(4)]
    mass0 = sum(wt for wt, _ in wt0_list)
    rem0 = den_int - mass0
    LAW_NEG_DATA[_n] = (den_int, wt0_list, rem0,
                        [(float(Fraction(wt, den_int)), y * SC_LAW_FLT) for wt, y in wt0_list],
                        float(Fraction(rem0, den_int)))

# Exact 4-bucket ClassLaw (T = 3) split5 data for n = 5
SPLIT5_DEN = TWO_A ** (5 * K)
SPLIT5_WTS = (
    law_wt(5, 0, 0),
    law_wt(5, 1, 0) + law_wt(5, 1, 1),
    law_wt(5, 2, 0) + law_wt(5, 2, 1) + law_wt(5, 2, 2),
)
SPLIT5_WTS = SPLIT5_WTS + (SPLIT5_DEN - sum(SPLIT5_WTS),)
SPLIT5_YQ = tuple(Fraction(law_y(5, w, 0)) * SC_LAW_Q for w in range(4))


def n4_of(c):
    return 0 if c[0] is None else c[0]

def sm_cut(c):
    return 4 if c[0] is not None else 5

def env_pSmHi(env, c):
    return env['pSm3Hi'] if c[0] is not None else env['pSmHi']

def env_pSmLo(env, c):
    return env['pSm3Lo'] if c[0] is not None else env['pSmLo']

def cell_sum(c):
    return n4_of(c) + c[1] + c[2] + c[3] + c[4]

def cell_count(M, c):
    n4 = n4_of(c)
    return (math.comb(M, n4) * math.comb(M - n4, c[1]) * math.comb(M - n4 - c[1], c[2]) *
            math.comb(M - n4 - c[1] - c[2], c[3]) * math.comb(M - n4 - c[1] - c[2] - c[3], c[4]))

def cell_disjoint(c1, c2):
    return c1[1:] != c2[1:] or (c1[0] is not None and c2[0] is not None and c1[0] != c2[0])

def check_cells_disjoint(cells):
    for i in range(len(cells)):
        for j in range(i + 1, len(cells)):
            if not cell_disjoint(cells[i], cells[j]):
                return False
    return True

def scan_mb(b):
    return 1 << (H - b)

def lmax_b(b, q):
    Msc = scan_mb(b)
    return 65 * ((q + 64 * Msc - 1) // (64 * Msc)) + (1 << 15)


# ---- Exact rational checker functions ----

def cell_mean_hi_q(b, var, env, c):
    Ksm = sm_cut(c)
    pLo = env_pSmLo(env, c)
    sm = sum((env['pW'][n] / pLo) * VAR_M1_HI[var][n] for n in range(Ksm))
    return (n4_of(c) * VAR_M1_HI[var][4] +
            c[1] * VAR_M1_HI[var][5] + c[2] * VAR_M1_HI[var][6] +
            c[3] * VAR_M1_HI[var][7] + c[4] * VAR_M1_HI[var][8] +
            ((1 << b) - cell_sum(c)) * sm)

def cell_mean_hi_cap5_q(b, var, is_cap5, env, c):
    Ksm = sm_cut(c)
    pLo = env_pSmLo(env, c)
    sm = sum((env['pW'][n] / pLo) * VAR_M1_HI[var][n] for n in range(Ksm))
    cap = is_cap5 and (var == 0)
    m6 = YM_MAX[5] if cap else VAR_M1_HI[var][6]
    m7 = YM_MAX[5] if cap else VAR_M1_HI[var][7]
    m8 = YM_MAX[5] if cap else VAR_M1_HI[var][8]
    return (n4_of(c) * VAR_M1_HI[var][4] +
            c[1] * VAR_M1_HI[var][5] + c[2] * m6 +
            c[3] * m7 + c[4] * m8 +
            ((1 << b) - cell_sum(c)) * sm)

def cell_mean_lo_q(b, var, env, c):
    Ksm = sm_cut(c)
    pHi = env_pSmHi(env, c)
    sm = sum((env['pWLo'][n] / pHi) * VAR_M1_LO[var][n] for n in range(Ksm))
    return (n4_of(c) * VAR_M1_LO[var][4] +
            c[1] * VAR_M1_LO[var][5] + c[2] * VAR_M1_LO[var][6] +
            c[3] * VAR_M1_LO[var][7] + c[4] * VAR_M1_LO[var][8] +
            ((1 << b) - cell_sum(c)) * sm)

def var_bin_hi_q(var, n):
    v = VAR_M2_HI[var][n] - VAR_M1_LO[var][n] ** 2
    return Fraction(0) if v <= 0 else v

def cell_var_hi_q(b, var, env, c):
    Ksm = sm_cut(c)
    pLo = env_pSmLo(env, c)
    pHi = env_pSmHi(env, c)
    smM2 = sum((env['pW'][n] / pLo) * VAR_M2_HI[var][n] for n in range(Ksm))
    smM1Lo = sum((env['pWLo'][n] / pHi) * VAR_M1_LO[var][n] for n in range(Ksm))
    smV = smM2 - smM1Lo ** 2
    if smV <= 0:
        smV = Fraction(0)
    return (n4_of(c) * var_bin_hi_q(var, 4) +
            c[1] * var_bin_hi_q(var, 5) + c[2] * var_bin_hi_q(var, 6) +
            c[3] * var_bin_hi_q(var, 7) + c[4] * var_bin_hi_q(var, 8) +
            ((1 << b) - cell_sum(c)) * smV)

def check_pois_env_q(b, N, env):
    M = 1 << b
    S = N + env['kMax']
    m = S - 1
    mu = env['mu']
    lam = Fraction(M) * mu
    delta = lam - Fraction(m)
    eLo = delta * delta / Fraction(2 * m) - delta * delta * delta / Fraction(3 * m * m)
    if not (mu > 0 and mu < 45 and mu < (1 << env['sExp']) and M < (1 << 32) and S >= 2 and
            delta > 0 and eLo >= 0 and env['tail'] > 0 and env['tail'] < 1):
        return False, "basic"
    if not (lam * lam <= env['tail'] * env['tail'] * delta * delta * Fraction(628, 100) * Fraction(m) *
            (exp_low(eLo, env['jTail'], 64) ** 2)):
        return False, "stirling"
    pW = env['pW']; pWLo = env['pWLo']
    if len(pW) != 45 or any(x < 0 for x in pW):
        return False, "pW len/neg"
    if not (1 <= pW[0] * exp_low(mu, env['jExp'], 64)):
        return False, "pW0"
    for n in range(44):
        if not (pW[n] * mu <= (n + 1) * pW[n + 1]):
            return False, f"pW[{n}]"
    if len(pWLo) != 10 or any(x < 0 for x in pWLo):
        return False, "pWLo len/neg"
    if not (pWLo[0] * exp_up(mu, env['sExp'], 128) <= 1):
        return False, "pWLo0"
    for n in range(9):
        if not ((n + 1) * pWLo[n + 1] <= pWLo[n] * mu):
            return False, f"pWLo[{n}]"
    if not (sum(pW[:5]) <= env['pSmHi'] and env['pSmLo'] <= sum(pWLo[:5]) and
            env['pSmLo'] > 0 and env['pSmHi'] <= 1):
        return False, "pSm"
    if not (sum(pW[:4]) <= env['pSm3Hi'] and env['pSm3Lo'] <= sum(pWLo[:4]) and
            env['pSm3Lo'] > 0 and env['pSm3Hi'] <= 1):
        return False, "pSm3"
    cells = env['cells']; cellP = env['cellP']; cellPLo = env['cellPLo']
    if not check_cells_disjoint(cells) or len(cellP) != len(cells) or len(cellPLo) != len(cells):
        return False, "cells len/disj"
    for i, c in enumerate(cells):
        cs = cell_sum(c)
        if cs > M or cellPLo[i] < 0:
            return False, f"cell[{i}] basic"
        n4 = n4_of(c)
        cnt = Fraction(cell_count(M, c))
        pHi = cnt * (pW[4] ** n4) * (pW[5] ** c[1]) * (pW[6] ** c[2]) * (pW[7] ** c[3]) * (pW[8] ** c[4]) * pow_up_q(128, env_pSmHi(env, c), M - cs)
        pLo = cnt * (pWLo[4] ** n4) * (pWLo[5] ** c[1]) * (pWLo[6] ** c[2]) * (pWLo[7] ** c[3]) * (pWLo[8] ** c[4]) * pow_lo_q(128, env_pSmLo(env, c), M - cs)
        if not (cellPLo[i] <= pLo and pHi <= cellP[i]):
            return False, f"cell[{i}] pLo/pHi"
    if not (env['restProb'] >= 0 and 1 - sum(cellPLo) <= env['restProb']):
        return False, "restProb"
    sumP = sum(pW[n] * YM1_HI[n] for n in range(44))
    sumC = sum(pW[n] * YN1_HI[n] for n in range(44))
    tail44 = pW[44] / (1 - mu / 45)
    if not (M * (sumP + tail44 * SCALE_Q) <= env['meanPTot']):
        return False, "meanPTot"
    if not (M * (sumC + tail44 * K * SCALE_Q) <= env['meanCTot']):
        return False, "meanCTot"
    cPLo = sum(cellPLo[i] * cell_mean_lo_q(b, 0, env, cells[i]) for i in range(len(cells)))
    cCLo = sum(cellPLo[i] * cell_mean_lo_q(b, 1, env, cells[i]) for i in range(len(cells)))
    if not (env['restP'] >= 0 and env['meanPTot'] - cPLo <= env['restP']):
        return False, "restP"
    if not (env['restC'] >= 0 and env['meanCTot'] - cCLo <= env['restC']):
        return False, "restC"
    return True, "ok"

def quad_pos_excess_q(var, n, sM, t):
    if n == 0:
        return Fraction(0)
    ym = VAR_MAX_Q[var][n]
    e = exp_up(t * ym, sM, 128)
    a2 = (e - 1 - t * ym) / (ym * ym)
    return rup(t * VAR_M1_HI[var][n] + a2 * VAR_M2_HI[var][n], 64)

def classlaw_pos_mgf_q(n, sM, t):
    den_int, wt_list, rem, yT, _, _, _ = LAW_POS_DATA[n]
    s1 = sum(Fraction(wt) * exp_up(t * Fraction(y) * SC_LAW_Q, sM, 64) for wt, y in wt_list)
    eT = exp_up(t * Fraction(yT) * SC_LAW_Q, sM, 64)
    return rup((s1 + Fraction(rem) * eT) / Fraction(den_int), 64)

def quad_neg_deficit_q(var, n, t):
    if n == 0:
        return Fraction(0)
    d = t * VAR_M1_LO[var][n] - (t * t / 2) * VAR_M2_HI[var][n]
    return Fraction(0) if d <= 0 else rdown(d, 64)

def classlaw_neg_mgf_q(n, jE, t):
    den_int, wt0_list, rem0, _, _ = LAW_NEG_DATA[n]
    s1 = sum(Fraction(wt) / exp_low(t * Fraction(y) * SC_LAW_Q, jE, 64) for wt, y in wt0_list)
    return rup((s1 + Fraction(rem0)) / Fraction(den_int), 64)

def classlaw_hinge_q(n, thr):
    den_int, wt_list, rem, yT, _, _, _ = LAW_POS_DATA[n]
    def hinge(y):
        return Fraction(0) if y <= thr else y - thr
    s1 = sum(Fraction(wt) * hinge(Fraction(y) * SC_LAW_Q) for wt, y in wt_list)
    hT = hinge(Fraction(yT) * SC_LAW_Q)
    return rup((s1 + Fraction(rem) * hT) / Fraction(den_int), 64)

def classlaw_exc_q(n, xLo: int, bStar: Fraction, meanRest: Fraction):
    den_int, wt_list, rem, yT, _, _, _ = LAW_POS_DATA[n]
    def fval(y: Fraction):
        h = (Fraction(0) if y <= bStar else y - bStar) + meanRest
        a0 = h / (S_Q - bStar)
        lin = Fraction(xLo) * a0
        arg = lin / (1 - a0)
        expB = (1 - Fraction(1) / exp_up(arg, 12, 64)) if arg < 16 else Fraction(1)
        return lin if lin <= expB else expB
    s1 = sum(Fraction(wt) * fval(Fraction(y) * SC_LAW_Q) for wt, y in wt_list)
    fT = fval(Fraction(yT) * SC_LAW_Q)
    return (s1 + Fraction(rem) * fT) / Fraction(den_int)

def classlaw_exc_f(n, xLo: int, bStar_f: float, meanRest_f: float) -> float:
    _, _, _, _, terms, rem_f, yT_f = LAW_POS_DATA[n]
    denom = S_FLT - bStar_f
    def fval(y_f: float) -> float:
        a0 = (max(0.0, y_f - bStar_f) + meanRest_f) / denom
        lin = xLo * a0
        expB = -fexpm1(-lin) if lin < 50.0 else 1.0
        return min(lin, expB)
    return sum(w_f * fval(y_f) for w_f, y_f in terms) + rem_f * fval(yT_f)

def check_chernoff_leaf_q(b, var, is_cap5, env, c, thr, is_hinge, ch):
    M = 1 << b
    n4 = n4_of(c)
    Ksm = sm_cut(c)
    cap = is_cap5 and (var == 0)
    if ch['val'] < 0:
        return False
    mode = ch['mode']
    if mode == 0:
        return (cell_mean_hi_cap5_q(b, var, is_cap5, env, c) <= ch['val']) if is_hinge else (1 <= ch['val'])
    if mode == 1:
        t = ch['t']; sM = ch['sM']; jE = ch['jE']
        lim = Fraction(1 << sM)
        if not (t > 0 and thr >= 0):
            return False
        if any(t * VAR_MAX_Q[var][n] >= lim for n in range(5)):
            return False
        if var == 0:
            if n4 > 0 and t * Fraction(law_y(4, 0, 0)) * SC_LAW_Q >= lim:
                return False
            if c[1] > 0 and t * Fraction(law_y(5, 0, 0)) * SC_LAW_Q >= lim:
                return False
            if is_cap5:
                if (c[2] > 0 or c[3] > 0 or c[4] > 0) and t * YM_MAX[5] >= lim:
                    return False
            else:
                for n, cnt in [(6, c[2]), (7, c[3]), (8, c[4])]:
                    if cnt > 0 and t * Fraction(law_y(n, 0, 0)) * SC_LAW_Q >= lim:
                        return False
        else:
            for n, cnt in [(5, c[1]), (6, c[2]), (7, c[3]), (8, c[4])]:
                if cnt > 0 and t * VAR_MAX_Q[var][n] >= lim:
                    return False
        pLo = env_pSmLo(env, c)
        smEx = sum((env['pW'][n] / pLo) * quad_pos_excess_q(var, n, sM, t) for n in range(Ksm))
        if not (ch['mSm'] >= 0 and 1 + smEx <= ch['mSm']):
            return False
        if n4 > 0:
            b4 = classlaw_pos_mgf_q(4, sM, t) if var == 0 else (1 + quad_pos_excess_q(var, 4, sM, t))
            if not (ch['m4'] >= 0 and b4 <= ch['m4']):
                return False
        bCap = exp_up(t * YM_MAX[5], sM, 64) if cap else None
        ms = [ch['m6'], ch['m7'], ch['m8'], ch['m9']]
        for idx, (n, cnt) in enumerate([(5, c[1]), (6, c[2]), (7, c[3]), (8, c[4])]):
            if cnt > 0:
                if cap and n >= 6:
                    bn = bCap
                else:
                    bn = classlaw_pos_mgf_q(n, sM, t) if var == 0 else (1 + quad_pos_excess_q(var, n, sM, t))
                if not (ms[idx] >= 0 and bn <= ms[idx]):
                    return False
        mgf = ((1 if n4 == 0 else pow_up_q(64, ch['m4'], n4)) *
               (1 if c[1] == 0 else ms[0] ** c[1]) *
               (1 if c[2] == 0 else ms[1] ** c[2]) *
               (1 if c[3] == 0 else ms[2] ** c[3]) *
               (1 if c[4] == 0 else ms[3] ** c[4]) *
               pow_up_q(64, ch['mSm'], M - cell_sum(c)))
        if is_hinge:
            return mgf <= ch['val'] * t * exp_low(t * thr + 1, jE, 64)
        else:
            return mgf <= ch['val'] * exp_low(t * thr, jE, 64)
    if mode == 2 and is_hinge:
        t = ch['t']; sM = ch['sM']; jE = ch['jE']
        if not (t > 0 and thr >= 0):
            return False
        pHi = env_pSmHi(env, c)
        smDef = sum((env['pWLo'][n] / pHi) * quad_neg_deficit_q(var, n, t) for n in range(Ksm))
        if not (ch['mSm'] >= 0 and 1 - smDef <= ch['mSm']):
            return False
        if n4 > 0:
            b4 = classlaw_neg_mgf_q(4, jE, t) if var == 0 else (1 - quad_neg_deficit_q(var, 4, t))
            if not (ch['m4'] >= 0 and b4 <= ch['m4']):
                return False
        ms = [ch['m6'], ch['m7'], ch['m8'], ch['m9']]
        for idx, (n, cnt) in enumerate([(5, c[1]), (6, c[2]), (7, c[3]), (8, c[4])]):
            if cnt > 0:
                if cap and n >= 6:
                    bn = Fraction(1)
                else:
                    bn = classlaw_neg_mgf_q(n, jE, t) if var == 0 else (1 - quad_neg_deficit_q(var, n, t))
                if not (ms[idx] >= 0 and bn <= ms[idx]):
                    return False
        mgf = ((1 if n4 == 0 else pow_up_q(64, ch['m4'], n4)) *
               (1 if c[1] == 0 else ms[0] ** c[1]) *
               (1 if c[2] == 0 else ms[1] ** c[2]) *
               (1 if c[3] == 0 else ms[2] ** c[3]) *
               (1 if c[4] == 0 else ms[3] ** c[4]) *
               pow_up_q(64, ch['mSm'], M - cell_sum(c)))
        meanHi = cell_mean_hi_cap5_q(b, var, is_cap5, env, c)
        if not (ch['negVal'] >= 0 and t * thr < Fraction(1 << sM)):
            return False
        if not (exp_up(t * thr, sM, 64) * mgf <= ch['negVal'] * t * E_LOW_Q):
            return False
        diff = Fraction(0) if meanHi <= thr else meanHi - thr
        return diff + ch['negVal'] <= ch['val']
    if mode == 3 and (not is_hinge) and (not is_cap5):
        mHi = cell_mean_hi_q(b, var, env, c)
        vHi = cell_var_hi_q(b, var, env, c)
        delta = thr - mHi
        return delta > 0 and vHi <= ch['val'] * (vHi + delta * delta)
    return False

def check_chernoff_q(b, var, is_cap5, env, c, thr, is_hinge, ch):
    if ch['kind'] == 'leaf':
        return check_chernoff_leaf_q(b, var, is_cap5, env, c, thr, is_hinge, ch['leaf'])
    if ch['kind'] == 'split5':
        if not (var == 0 and c[1] == 1 and c[2] == 0 and c[3] == 0 and c[4] == 0 and thr >= 0 and ch['val'] >= 0):
            return False
        c0 = (c[0], 0, 0, 0, 0)
        subs = ch['subs']
        if len(subs) != 4:
            return False
        for w in range(4):
            sw = subs[w]
            if sw['val'] < 0:
                return False
            yw = SPLIT5_YQ[w]
            if thr <= yw:
                if is_hinge:
                    if not ((yw - thr) + cell_mean_hi_q(b, 0, env, c0) <= sw['val']):
                        return False
                else:
                    if not (1 <= sw['val']):
                        return False
            else:
                if not check_chernoff_leaf_q(b, 0, False, env, c0, thr - yw, is_hinge, sw):
                    return False
        comb = sum(Fraction(SPLIT5_WTS[w]) * subs[w]['val'] for w in range(4)) / Fraction(SPLIT5_DEN)
        return comb <= ch['val']
    return False

def check_exact_n6_q(b, N, kMax, n6):
    S = N + kMax
    M = 1 << b
    M1 = M - 1
    M2 = M - 2
    if not (b >= 2 and S >= 50 and S < (1 << 32)):
        return False
    pM = Fraction(1, M)
    qM = Fraction(M1, M)
    r8 = Fraction(S - 8, 9 * M1)
    pBin6Hi = Fraction(math.comb(S, 6)) * (pM ** 6) * pow_up_q(128, qM, S - 6)
    pBin7Hi = Fraction(math.comb(S, 7)) * (pM ** 7) * pow_up_q(128, qM, S - 7)
    pBin8Hi = Fraction(math.comb(S, 8)) * (pM ** 8) * pow_up_q(128, qM, S - 8)
    R = S - 6
    p0 = Fraction(1, M1)
    q0 = Fraction(M2, M1)
    r44 = Fraction(R - 44, 45 * M2)
    sumRest = sum(
        Fraction(math.comb(R, j)) * (p0 ** j) * (pow_up_q(128, q0, R - j) if j < 8 else Fraction(1)) * YM1_HI[j]
        for j in range(44)
    )
    tailRest = Fraction(math.comb(R, 44)) * (p0 ** 44) / (1 - r44) * SCALE_Q
    r44M = Fraction(S - 44, 45 * M1)
    sum8M = sum(Fraction(math.comb(S, j)) * (pM ** j) * YM1_HI[j] for j in range(8, 44))
    tail44M = Fraction(math.comb(S, 44)) * (pM ** 44) / (1 - r44M) * SCALE_Q
    return (n6['pBin6'] >= 0 and pBin6Hi <= n6['pBin6'] and
            n6['pBin7'] >= 0 and pBin7Hi <= n6['pBin7'] and
            r8 < 1 and n6['pBin8Ge'] >= 0 and pBin8Hi / (1 - r8) <= n6['pBin8Ge'] and
            r44 < 1 and n6['meanRest'] >= 0 and Fraction(M1) * (sumRest + tailRest) <= n6['meanRest'] and
            r44M < 1 and n6['price8Ge'] >= 0 and
            Fraction(M) * (sum8M + tail44M + n6['pBin8Ge'] * n6['meanRest']) <= n6['price8Ge'])

def check_delta_cand_q(b, envD, dc):
    if dc['cellIdx'] >= len(envD['cells']):
        return False
    c = envD['cells'][dc['cellIdx']]
    if not (Fraction(1, 1 << 100) <= dc['rEff'] <= 1 and
            Fraction(K + 1) * (2 - dc['rEff']) <= NB * dc['rEff'] and
            Fraction(K + 1) * 2 <= S_Q and
            NB * dc['rEff'] <= S_Q):
        return False
    return check_chernoff_q(b, 0, False, envD, c, 2 - dc['rEff'], False, dc['pCut'])

def staircase_val_q(uHi1: Fraction, jDel: int, deltaCands, choices):
    prev = Fraction(0)
    acc = Fraction(0)
    for j in choices:
        dc = deltaCands[j]
        expF = 1 - Fraction(1) / exp_low(uHi1 * (NB * dc['rEff']), jDel, 64)
        if prev <= expF:
            step = expF - prev
            prev = expF
        else:
            step = Fraction(0)
        keep = (1 - dc['pCut']['val']) if dc['pCut']['val'] <= 1 else Fraction(0)
        acc += step * keep
    return acc

def check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv):
    uLo = Fraction(iv['xLo'], S_INT)
    uHi = Fraction(iv['xHi'], S_INT)
    Msc = scan_mb(b)
    lmaxHi = lmax_b(b, iv['xHi'])
    denHi = S_Q - Fraction(iv['xHi'] + (1 << 32) + (Msc - 1) * lmaxHi)
    lwHi = Fraction(2 * Msc - 1) / (Fraction(Msc) * denHi)
    xlw = Fraction(iv['xHi']) * lwHi
    rTilt = 320 if 20 * iv['xHi'] < S_INT else 32
    tilted = exp_up((rTilt - 1) * xlw, 12)
    binE = tilted / (rTilt ** (envE['kMax'] + 1))
    binD = tilted / (rTilt ** (envD['kMax'] + 1))
    excTab = excTabs[iv['excIdx']]
    bStar = excTab['thr']
    cStar = bStar / (1 - bStar / S_Q) - 1
    bLoUb = (1 - uLo) / exp_low(uLo, 16, 64)
    excCells = Fraction(0)
    cut32 = Fraction(1, 1 << 32)
    for i in range(len(envE['cells'])):
        p = envE['cellP'][i]
        h = excTab['certs'][i]['val']
        if not (h < S_Q - bStar):
            return False, Fraction(999)
        a0 = h / (S_Q - bStar)
        lin = Fraction(iv['xLo']) * a0
        if lin <= cut32:
            term = lin
        else:
            arg = lin / (1 - a0)
            expB = (1 - Fraction(1) / exp_up(arg, 12)) if arg < 16 else Fraction(1)
            term = lin if lin <= expB else expB
        excCells += p * term
    excRest = min(bLoUb * envE['restProb'], uLo * envE['restP'])
    if exactN6 is None:
        excN6 = Fraction(0)
    else:
        if not (Fraction(law_y(6, 0, 0)) * SC_LAW_Q + exactN6['meanRest'] < S_Q - bStar and
                Fraction(law_y(7, 0, 0)) * SC_LAW_Q + exactN6['meanRest'] < S_Q - bStar):
            return False, Fraction(999)
        f6 = classlaw_exc_q(6, iv['xLo'], bStar, exactN6['meanRest'])
        f7 = classlaw_exc_q(7, iv['xLo'], bStar, exactN6['meanRest'])
        t8 = min(bLoUb * Fraction(1 << b) * exactN6['pBin8Ge'], uLo * exactN6['price8Ge'])
        excN6 = (bLoUb * Fraction(1 << b) * (exactN6['pBin6'] * f6 + exactN6['pBin7'] * f7) + t8 + binE) / (2 * uLo)
    excRat = ((bLoUb * excCells + excRest) / (1 - envE['tail']) + binE) / (2 * uLo) + excN6
    lossRat = (1 - iv['bLo']) / (2 * uLo)
    meanP_mul = envE['meanPTot'] / (1 - envE['tail']) + S_Q * binE
    gNewRat = (lwHi / 2) * (meanP_mul * (1 + (Fraction(K + 1) * (iv['bHi'] / NB) if iv['useBellman'] else 0)))
    price2Rat = (uHi * lwHi / 2) * meanP_mul
    pfLo = 1 - Fraction(1) / (S_Q - Fraction(iv['xHi']))
    wMinArg = Fraction(2 * iv['xHi']) / (S_Q - Fraction(iv['xHi']) - 1)
    wMinLo = Fraction(1) / exp_up(wMinArg, 10, 64)
    covAQ = Fraction(N, 1 << b) + Fraction(iv['xHi'] + (Msc - 1) * lmaxHi, S_INT)
    c1Q = Fraction(2) - Fraction(1, 1 << (H - b))
    l1Q = covAQ + uHi * c1Q
    bLo_ok = (iv['bLo'] <= (1 - uLo) * (1 - uLo)) or (
        Fraction(iv['xLo']) / (S_Q - 1) < 16 and iv['bLo'] * exp_up(Fraction(iv['xLo']) / (S_Q - 1), 14, 64) <= 1 - uLo)
    bHi_ok = (iv['bHi'] <= (1 - Fraction(1, S_INT)) * (1 - uHi) * (1 - uHi)) or (
        Fraction(iv['xHi']) / (S_Q - 1) < 16 and iv['bHi'] * exp_up(Fraction(iv['xHi']) / (S_Q - 1), 14, 64) <= (1 - Fraction(1, S_INT)) * (1 - uHi))
    okCommon = (1 <= iv['xLo'] <= iv['xHi'] and 2 * iv['xHi'] < S_INT and
                iv['xHi'] + (1 << 32) + (Msc - 1) * lmaxHi + (2 * Msc - 1) <= S_INT and
                (rTilt - 1) * xlw < 4096 and wMinArg < 16 and iv['excIdx'] < len(excTabs) and
                0 <= bStar < S_Q and cStar >= 0 and uLo * cStar < 16 and
                (cStar <= 1 or (1 - uLo) * exp_up(uLo * cStar, 14, 64) <= 1) and
                bLoUb >= 0 and
                iv['bLo'] >= 0 and bLo_ok and
                iv['bHi'] >= 0 and bHi_ok)
    targetRat = (1 - Fraction(1, 1 << 40)) * (1 + Fraction(1, iv['xHi']))
    useTabs = (iv['nearIdx'] < len(nearTabs) and iv['p1Idx'] < len(p1Tabs) and
               nearTabs[iv['nearIdx']]['thr'] == p1Tabs[iv['p1Idx']]['thr'])
    p1Thr = p1Tabs[iv['p1Idx']]['thr'] if useTabs else Fraction(0)
    if useTabs:
        nt = nearTabs[iv['nearIdx']]
        nearCells = sum(envE['cellP'][i] * nt['certs'][i]['val'] for i in range(len(envE['cells'])))
        p1Hinge = (nearCells + envE['restP']) / (1 - envE['tail']) + S_Q * binE
        pt = p1Tabs[iv['p1Idx']]
        p1Cells = sum(envE['cellP'][i] * pt['certs'][i]['val'] for i in range(len(envE['cells'])))
        p1Prob = (p1Cells + envE['restProb']) / (1 - envE['tail']) + binE
    else:
        p1Hinge = meanP_mul
        p1Prob = Fraction(1)
    covCells = Fraction(0)
    cov_mv = envE.get('_cov_mv')
    if cov_mv is None:
        cov_mv = [(cell_mean_hi_q(b, 0, envE, c), cell_var_hi_q(b, 0, envE, c)) for c in envE['cells']]
        envE['_cov_mv'] = cov_mv
    for i, (m, v) in enumerate(cov_mv):
        p = envE['cellP'][i]
        lin = (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
        covCells += p * (lin if lin <= 1 else Fraction(1))
    covRat = ((covCells + envE['restProb']) / (1 - envE['tail']) + binE) / 2
    if not iv['useBellman']:
        tot = lossRat + excRat + gNewRat
        return (okCommon and tot <= targetRat), tot - targetRat
    ccArg = Fraction(iv['xHi'] * (V + 1)) / (S_Q - Fraction(V + 1))
    ccLo = Fraction(1) / exp_up(ccArg, 10, 64)
    dcap = iv['bHi'] / NB
    sCap = iv['rCap'] * iv['bHi']
    hRat = (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    if len(iv['candChoices']) != len(envD['cells']):
        return False, Fraction(999)
    uHi1 = Fraction(iv['xHi'] - 1, S_INT)
    dlbPois = Fraction(0)
    for i, ch_list in enumerate(iv['candChoices']):
        for j in ch_list:
            if not (0 <= j < len(deltaCands)):
                return False, Fraction(999)
            dc = deltaCands[j]
            if not (dc['cellIdx'] == i and dc['rEff'] <= iv['rCap']):
                return False, Fraction(999)
        dlbPois += envD['cellPLo'][i] * (iv['bHi'] / NB) * staircase_val_q(uHi1, iv['jDel'], deltaCands, ch_list)
    dcapRatHi = min(dcap / (2 * uLo), sCap / 2)
    dlbPosRat = Fraction(iv['xLo'] - 1, iv['xLo']) * (dlbPois / (2 * uHi1))
    if iv['useMulDelta']:
        dlbRat = dlbPosRat / (1 - envD['tail']) - dcapRatHi * (envD['tail'] / (1 - envD['tail']) + binD)
    else:
        dlbRat = dlbPosRat - dcapRatHi * (envD['tail'] + binD)
    nearDropRat = (Fraction(1 << 32, S_INT) * (sCap + 3 * dcap)) / 2
    okB = (okCommon and iv['xLo'] >= 2 and iv['bHi'] > 0 and 0 <= iv['rCap'] <= 1 and ccArg < 16 and
           sCap + 3 * dcap <= Fraction(1, 2) * (1 - Fraction(1, S_INT)) * pfLo * iv['bHi'] and
           sCap + 3 * dcap <= pfLo * ccLo * iv['bHi'] and
           covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap <= wMinLo * pfLo * iv['bHi'] and
           covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap + wMinLo * pfLo * (3 * uHi) <= wMinLo * pfLo and
           l1Q + uHi * p1Thr <= wMinLo * pfLo * iv['bHi'] and
           l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) <= wMinLo * pfLo and
           dlbRat >= 0)
    tot = lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat
    return (okB and tot <= targetRat), tot - targetRat


# ---- Dyadic rational constructors ----

def dyadic_up(x: float, bits: int = 36) -> Fraction:
    if x <= 0:
        return Fraction(0)
    e = max(0, bits - int(math.floor(flog2(x)))) if x > 0 else bits
    e = min(e, 128)
    s = 1 << e
    return Fraction(int(math.ceil(x * s)), s)

def dyadic_down(x: float, bits: int = 36) -> Fraction:
    if x <= 0:
        return Fraction(0)
    e = max(0, bits - int(math.floor(flog2(x)))) if x > 0 else bits
    e = min(e, 128)
    s = 1 << e
    return Fraction(int(math.floor(x * s)), s)

def dyadic_near(x: float, bits: int = 24) -> Fraction:
    if x <= 0:
        return Fraction(0)
    e = max(0, bits - int(math.floor(flog2(x))))
    e = min(e, 64)
    s = 1 << e
    return Fraction(max(1, int(round(x * s))), s)


def rup_rel(x: Fraction, bits: int = 44) -> Fraction:
    if x <= 0:
        return Fraction(0)
    bl = x.numerator.bit_length() - x.denominator.bit_length()
    P = max(bits, bits - bl)
    return rup(x, P)

def rdown_rel(x: Fraction, bits: int = 44) -> Fraction:
    if x <= 0:
        return Fraction(0)
    bl = x.numerator.bit_length() - x.denominator.bit_length()
    P = max(bits, bits - bl)
    return rdown(x, P)


# ---- Exact certificate builders ----

def build_pois_env_exact(b: int, N: int, kMax: int, d_sig: float, min_pcell: float = 2e-6,
                         split_n4_cells=()):
    M = 1 << b
    S = N + kMax
    m = S - 1
    lam_flt = S + d_sig * math.sqrt(S)
    mu = rup(Fraction(int(math.ceil(lam_flt)), M), 44)
    lam = Fraction(M) * mu
    delta = lam - Fraction(m)
    eLo = delta * delta / Fraction(2 * m) - delta * delta * delta / Fraction(3 * m * m)
    eLo_f = float(eLo)
    jTail = max(16, min(48, int(math.ceil(3.5 * eLo_f + 16))))
    jExp = max(20, min(32, int(math.ceil(3.5 * float(mu) + 18))))
    sExp = 48

    # Tail upper bound: lam / (delta * sqrt(6.28 * m) * expLow(eLo))
    el_tail = exp_low(eLo, jTail, 64)
    rhs_sq = (lam * lam) / (delta * delta * Fraction(628, 100) * Fraction(m) * el_tail * el_tail)
    tail = rup_rel(dyadic_up(math.sqrt(float(rhs_sq)) * (1.0 + 1e-12), 48), 48)
    while lam * lam > tail * tail * delta * delta * Fraction(628, 100) * Fraction(m) * el_tail * el_tail:
        tail = rup_rel(tail * Fraction(1000001, 1000000), 48)

    # Poisson upper weights pW[0..44] (relative precision so pW[44] stays ~10^-90!)
    pW = [rup_rel(Fraction(1, 1) / exp_low(mu, jExp, 64), 60)]
    for n in range(44):
        pW.append(rup_rel(pW[-1] * mu / Fraction(n + 1), 60))
    # Poisson lower weights pWLo[0..9] (128-bit expUp + 84-bit rounding so (1-eps)^(2^30) stays tight)
    pWLo = [rdown_rel(Fraction(1, 1) / exp_up(mu, sExp, 128), 84)]
    for n in range(9):
        pWLo.append(rdown_rel(pWLo[-1] * mu / Fraction(n + 1), 84))

    pSmHi = min(Fraction(1, 1), rup(sum(pW[:5]), 84))
    pSmLo = rdown(sum(pWLo[:5]), 84)
    pSm3Hi = min(Fraction(1, 1), rup(sum(pW[:4]), 84))
    pSm3Lo = rdown(sum(pWLo[:4]), 84)

    # Select cells using float estimate
    pW_f = [float(x) for x in pW[:10]]
    pSm_f = float(pSmHi)
    pSm3_f = float(pSm3Hi)
    logM = flgamma(M + 1)
    lpsm = flog(pSm_f)
    lpsm3 = flog(pSm3_f)
    lp4 = flog(pW_f[4])
    lp = [flog(pW_f[n]) for n in [5, 6, 7, 8]]
    split_set = set(split_n4_cells)
    cells = []
    for n6 in range(14):
        for n7 in range(6):
            for n8 in range(3):
                for n9 in range(2):
                    nt = n6 + n7 + n8 + n9
                    if nt > M:
                        continue
                    p = fexp(logM - flgamma(n6+1) - flgamma(n7+1) - flgamma(n8+1) - flgamma(n9+1)
                                 - flgamma(M - nt + 1) + n6*lp[0] + n7*lp[1] + n8*lp[2] + n9*lp[3] + (M-nt)*lpsm)
                    if p >= min_pcell:
                        if (n6, n7, n8, n9) in split_set:
                            n4_mean = (M - nt) * pW_f[4] / pSm_f
                            k4_max = min(M - nt, int(n4_mean + 16.0 * math.sqrt(max(1.0, n4_mean)) + 50))
                            for k4 in range(k4_max + 1):
                                nt4 = nt + k4
                                p4 = fexp(logM - flgamma(k4+1) - flgamma(n6+1) - flgamma(n7+1) - flgamma(n8+1) - flgamma(n9+1)
                                          - flgamma(M - nt4 + 1) + k4*lp4 + n6*lp[0] + n7*lp[1] + n8*lp[2] + n9*lp[3] + (M - nt4)*lpsm3)
                                if p4 >= min_pcell:
                                    cells.append((k4, n6, n7, n8, n9))
                        else:
                            cells.append((None, n6, n7, n8, n9))

    cellP = []
    cellPLo = []
    for c in cells:
        cs = cell_sum(c)
        n4 = n4_of(c)
        cnt = Fraction(cell_count(M, c))
        pSHi = pSm3Hi if c[0] is not None else pSmHi
        pSLo = pSm3Lo if c[0] is not None else pSmLo
        pHi = cnt * (pW[4] ** n4) * (pW[5] ** c[1]) * (pW[6] ** c[2]) * (pW[7] ** c[3]) * (pW[8] ** c[4]) * pow_up_q(128, pSHi, M - cs)
        pLo = cnt * (pWLo[4] ** n4) * (pWLo[5] ** c[1]) * (pWLo[6] ** c[2]) * (pWLo[7] ** c[3]) * (pWLo[8] ** c[4]) * pow_lo_q(128, pSLo, M - cs)
        cellP.append(rup_rel(pHi, 44))
        cellPLo.append(rdown_rel(pLo, 44))

    restProb = max(Fraction(0), rup_rel(1 - sum(cellPLo), 44))
    sumP = sum(pW[n] * YM1_HI[n] for n in range(44))
    sumC = sum(pW[n] * YN1_HI[n] for n in range(44))
    tail44 = pW[44] / (1 - mu / 45)
    meanPTot = rup_rel(M * (sumP + tail44 * SCALE_Q), 48)
    meanCTot = rup_rel(M * (sumC + tail44 * K * SCALE_Q), 48)

    env = dict(
        kMax=kMax, mu=mu, jExp=jExp, sExp=sExp, jTail=jTail,
        pW=pW, pWLo=pWLo, pSmHi=pSmHi, pSmLo=pSmLo, pSm3Hi=pSm3Hi, pSm3Lo=pSm3Lo, tail=tail,
        cells=cells, cellP=cellP, cellPLo=cellPLo, restProb=restProb,
        meanPTot=meanPTot, meanCTot=meanCTot, restP=Fraction(0), restC=Fraction(0),
    )
    cPLo = sum(cellPLo[i] * cell_mean_lo_q(b, 0, env, cells[i]) for i in range(len(cells)))
    cCLo = sum(cellPLo[i] * cell_mean_lo_q(b, 1, env, cells[i]) for i in range(len(cells)))
    env['restP'] = max(Fraction(0), rup_rel(meanPTot - cPLo, 44))
    env['restC'] = max(Fraction(0), rup_rel(meanCTot - cCLo, 44))
    ok, msg = check_pois_env_q(b, N, env)
    assert ok, f"build_pois_env_exact failed: {msg}"
    return env


def build_exact_n6_exact(b: int, N: int, kMax: int):
    S = N + kMax
    M = 1 << b
    M1 = M - 1
    M2 = M - 2
    pM = Fraction(1, M)
    qM = Fraction(M1, M)
    r8 = Fraction(S - 8, 9 * M1)
    pBin6 = rup_rel(Fraction(math.comb(S, 6)) * (pM ** 6) * pow_up_q(128, qM, S - 6), 48)
    pBin7 = rup_rel(Fraction(math.comb(S, 7)) * (pM ** 7) * pow_up_q(128, qM, S - 7), 48)
    pBin8Hi = Fraction(math.comb(S, 8)) * (pM ** 8) * pow_up_q(128, qM, S - 8)
    pBin8Ge = rup_rel(pBin8Hi / (1 - r8), 48)
    R = S - 6
    p0 = Fraction(1, M1)
    q0 = Fraction(M2, M1)
    r44 = Fraction(R - 44, 45 * M2)
    sumRest = sum(
        Fraction(math.comb(R, j)) * (p0 ** j) * (pow_up_q(128, q0, R - j) if j < 8 else Fraction(1)) * YM1_HI[j]
        for j in range(44)
    )
    tailRest = Fraction(math.comb(R, 44)) * (p0 ** 44) / (1 - r44) * SCALE_Q
    meanRest = rup_rel(Fraction(M1) * (sumRest + tailRest), 48)
    r44M = Fraction(S - 44, 45 * M1)
    sum8M = sum(Fraction(math.comb(S, j)) * (pM ** j) * YM1_HI[j] for j in range(8, 44))
    tail44M = Fraction(math.comb(S, 44)) * (pM ** 44) / (1 - r44M) * SCALE_Q
    price8Ge = rup_rel(Fraction(M) * (sum8M + tail44M + pBin8Ge * meanRest), 48)
    n6 = dict(pBin6=pBin6, pBin7=pBin7, pBin8Ge=pBin8Ge, meanRest=meanRest, price8Ge=price8Ge)
    assert check_exact_n6_q(b, N, kMax, n6), "build_exact_n6_exact failed"
    return n6


def build_chernoff_leaf_exact(b: int, env, c, var: int, is_cap5: bool, thr: Fraction, is_hinge: bool):
    """Find best exact ChernoffLeaf (mode 0, 1, or 2) verified by check_chernoff_leaf_q."""
    M = 1 << b
    _, n6, n7, n8, n9 = c
    n4 = n4_of(c)
    Ksm = sm_cut(c)
    M_sm = M - cell_sum(c)
    cap = is_cap5 and (var == 0)
    thr_f = float(thr)
    pW_f = [float(x) for x in env['pW'][:6]]
    pWLo_f = [float(x) for x in env['pWLo'][:6]]
    pSmHi_f = float(env_pSmHi(env, c))
    pSmLo_f = float(env_pSmLo(env, c))
    mean_hi_q = cell_mean_hi_cap5_q(b, var, is_cap5, env, c)
    mean_hi_f = float(mean_hi_q)
    ym5_flt = float(YM_MAX[5])

    # Candidate mode 0 (trivial)
    best_ch = dict(
        mode=0, t=Fraction(0), sM=0, jE=0,
        mSm=Fraction(0), m4=Fraction(0), m6=Fraction(0), m7=Fraction(0), m8=Fraction(0), m9=Fraction(0),
        negVal=Fraction(0), val=rup(mean_hi_q, 40) if is_hinge else Fraction(1)
    )
    best_val = float(best_ch['val'])

    if thr_f <= 0:
        return best_ch

    # Candidate mode 3 (Cantelli one-sided Chebyshev, prob tail without 5-cap): zero expUp, beats Chernoff near mean!
    if (not is_hinge) and (not is_cap5):
        mHi_q = cell_mean_hi_q(b, var, env, c)
        if thr > mHi_q:
            delta_q = thr - mHi_q
            vHi_q = cell_var_hi_q(b, var, env, c)
            val_cant = rup_rel(vHi_q / (vHi_q + delta_q * delta_q), 40)
            if val_cant < best_ch['val']:
                ch3 = dict(
                    mode=3, t=Fraction(0), sM=0, jE=0,
                    mSm=Fraction(0), m4=Fraction(0), m6=Fraction(0), m7=Fraction(0), m8=Fraction(0), m9=Fraction(0),
                    negVal=Fraction(0), val=val_cant,
                )
                if check_chernoff_leaf_q(b, var, is_cap5, env, c, thr, is_hinge, ch3):
                    best_ch = ch3
                    best_val = float(ch3['val'])

    def eval_mode1_flt(t_f):
        sm_ex = 0.0
        for n in range(1, Ksm):
            ym = VAR_MAX_FLT[var][n]
            u = t_f * ym
            if u > 400: return float('inf')
            a2 = 0.5 * t_f * t_f * (1.0 + u / 3.0 + u * u / 12.0) if u < 1e-4 else (fexp(u) - 1.0 - u) / (ym * ym)
            sm_ex += (pW_f[n] / pSmLo_f) * (t_f * VAR_M1_FLT[var][n] + a2 * VAR_M2_FLT[var][n])
        lv = M_sm * flog1p(sm_ex) - t_f * thr_f + (-1.0 - flog(t_f) if is_hinge else 0.0)
        if n4 > 0:
            if var == 0:
                _, _, _, _, terms, rem, yT = LAW_POS_DATA[4]
                if t_f * terms[0][1] > 400: return float('inf')
                mb4 = sum(w * fexp(t_f * y) for w, y in terms) + rem * fexp(t_f * yT)
                lv += n4 * flog(mb4)
            else:
                ym = VAR_MAX_FLT[var][4]; u = t_f * ym
                if u > 400: return float('inf')
                a2 = 0.5 * t_f * t_f * (1.0 + u / 3.0 + u * u / 12.0) if u < 1e-4 else (fexp(u) - 1.0 - u) / (ym * ym)
                ex4 = t_f * VAR_M1_FLT[var][4] + a2 * VAR_M2_FLT[var][4]
                lv += n4 * flog1p(ex4)
        for n, cnt in [(5, n6), (6, n7), (7, n8), (8, n9)]:
            if cnt > 0:
                if cap and n >= 6:
                    if t_f * ym5_flt > 400: return float('inf')
                    lv += cnt * (t_f * ym5_flt)
                elif var == 0:
                    _, _, _, _, terms, rem, yT = LAW_POS_DATA[n]
                    if t_f * terms[0][1] > 400: return float('inf')
                    mb = sum(w * fexp(t_f * y) for w, y in terms) + rem * fexp(t_f * yT)
                    lv += cnt * flog(mb)
                else:
                    ym = VAR_MAX_FLT[var][n]; u = t_f * ym
                    if u > 400: return float('inf')
                    a2 = 0.5 * t_f * t_f * (1.0 + u / 3.0 + u * u / 12.0) if u < 1e-4 else (fexp(u) - 1.0 - u) / (ym * ym)
                    mb = 1.0 + t_f * VAR_M1_FLT[var][n] + a2 * VAR_M2_FLT[var][n]
                    lv += cnt * flog(mb)
        return fexp(lv) if lv < 400 else float('inf')

    def eval_mode2_flt(t_f):
        sm_def = 0.0
        for n in range(1, Ksm):
            d = t_f * VAR_M1_LO_FLT[var][n] - 0.5 * t_f * t_f * VAR_M2_FLT[var][n]
            if d > 0:
                sm_def += (pWLo_f[n] / pSmHi_f) * d
        if sm_def >= 1.0: return float('inf')
        lv = M_sm * flog1p(-sm_def) + t_f * thr_f - 1.0 - flog(t_f)
        if n4 > 0:
            if var == 0:
                _, _, _, terms, rem0 = LAW_NEG_DATA[4]
                mb4 = sum(w * fexp(-t_f * y) for w, y in terms) + rem0
                if mb4 <= 0: return float('inf')
                lv += n4 * flog(mb4)
            else:
                d4 = max(0.0, t_f * VAR_M1_LO_FLT[var][4] - 0.5 * t_f * t_f * VAR_M2_FLT[var][4])
                if d4 >= 1.0: return float('inf')
                lv += n4 * flog1p(-d4)
        for n, cnt in [(5, n6), (6, n7), (7, n8), (8, n9)]:
            if cnt > 0:
                if cap and n >= 6:
                    mb = 1.0
                elif var == 0:
                    _, _, _, terms, rem0 = LAW_NEG_DATA[n]
                    mb = sum(w * fexp(-t_f * y) for w, y in terms) + rem0
                else:
                    d = max(0.0, t_f * VAR_M1_LO_FLT[var][n] - 0.5 * t_f * t_f * VAR_M2_FLT[var][n])
                    mb = 1.0 - d
                if mb <= 0: return float('inf')
                lv += cnt * flog(mb)
        return (max(0.0, mean_hi_f - thr_f) + fexp(lv)) if lv < 400 else float('inf')

    def make_exact_mode1(t_f):
        t_q = dyadic_near(t_f, 16)
        if t_q <= 0:
            return None
        big_us = []
        if var == 0:
            if n4 > 0:
                big_us.append(float(t_q * Fraction(law_y(4, 0, 0)) * SC_LAW_Q))
            if n6 > 0:
                big_us.append(float(t_q * Fraction(law_y(5, 0, 0)) * SC_LAW_Q))
            if is_cap5:
                if n7 > 0 or n8 > 0 or n9 > 0:
                    big_us.append(float(t_q * YM_MAX[5]))
            else:
                for n, cnt in [(6, n7), (7, n8), (8, n9)]:
                    if cnt > 0:
                        big_us.append(float(t_q * Fraction(law_y(n, 0, 0)) * SC_LAW_Q))
        else:
            for n, cnt in [(5, n6), (6, n7), (7, n8), (8, n9)]:
                if cnt > 0:
                    big_us.append(float(t_q * VAR_MAX_Q[var][n]))
        max_u = max([float(t_q * VAR_MAX_Q[var][n]) for n in range(5)] + big_us)
        sM = int(math.ceil(flog2(max(1.0, max_u)))) + 15
        u_e = float(t_q * thr) + (1.0 if is_hinge else 0.0)
        jE = int(math.ceil(1.7 * u_e + 18))
        pLo = env_pSmLo(env, c)
        smEx = sum((env['pW'][n] / pLo) * quad_pos_excess_q(var, n, sM, t_q) for n in range(Ksm))
        mSm = rup(1 + smEx, 60)
        if n4 == 0:
            m4 = Fraction(0)
        else:
            b4 = classlaw_pos_mgf_q(4, sM, t_q) if var == 0 else (1 + quad_pos_excess_q(var, 4, sM, t_q))
            m4 = rup(b4, 60)
        bCap = exp_up(t_q * YM_MAX[5], sM, 64) if cap else None
        ms = []
        for n, cnt in [(5, n6), (6, n7), (7, n8), (8, n9)]:
            if cnt == 0:
                ms.append(Fraction(0))
            else:
                if cap and n >= 6:
                    bn = bCap
                else:
                    bn = classlaw_pos_mgf_q(n, sM, t_q) if var == 0 else (1 + quad_pos_excess_q(var, n, sM, t_q))
                ms.append(rup(bn, 60))
        mgf = ((1 if n4 == 0 else pow_up_q(64, m4, n4)) *
               (1 if n6 == 0 else ms[0] ** n6) * (1 if n7 == 0 else ms[1] ** n7) *
               (1 if n8 == 0 else ms[2] ** n8) * (1 if n9 == 0 else ms[3] ** n9) *
               pow_up_q(64, mSm, M_sm))
        denom = (t_q * exp_low(t_q * thr + 1, jE, 64)) if is_hinge else exp_low(t_q * thr, jE, 64)
        val_raw = mgf / denom
        if val_raw >= best_ch['val']:
            return None
        val = rup_rel(val_raw, 40)
        ch = dict(mode=1, t=t_q, sM=sM, jE=jE, mSm=mSm, m4=m4, m6=ms[0], m7=ms[1], m8=ms[2], m9=ms[3],
                  negVal=Fraction(0), val=val)
        return ch if check_chernoff_leaf_q(b, var, is_cap5, env, c, thr, is_hinge, ch) else None

    def make_exact_mode2(t_f):
        t_q = dyadic_near(t_f, 16)
        if t_q <= 0:
            return None
        u_thr = float(t_q * thr)
        if u_thr > 24.0:
            return None
        sM = int(math.ceil(flog2(max(1.0, u_thr)))) + 15
        neg_us = [0.0]
        if var == 0:
            if n4 > 0:
                neg_us.append(float(t_q * Fraction(law_y(4, 0, 0)) * SC_LAW_Q))
            if n6 > 0:
                neg_us.append(float(t_q * Fraction(law_y(5, 0, 0)) * SC_LAW_Q))
            if not is_cap5:
                for n, cnt in [(6, n7), (7, n8), (8, n9)]:
                    if cnt > 0:
                        neg_us.append(float(t_q * Fraction(law_y(n, 0, 0)) * SC_LAW_Q))
        max_neg_u = max(neg_us)
        if max_neg_u > 16.0:
            return None
        jE = max(8, min(52, int(math.ceil(2.6 * max_neg_u + 10))))
        pHi = env_pSmHi(env, c)
        smDef = sum((env['pWLo'][n] / pHi) * quad_neg_deficit_q(var, n, t_q) for n in range(Ksm))
        if 1 - smDef <= 0:
            return None
        mSm = rup(1 - smDef, 60)
        if n4 == 0:
            m4 = Fraction(0)
        else:
            b4 = classlaw_neg_mgf_q(4, jE, t_q) if var == 0 else (1 - quad_neg_deficit_q(var, 4, t_q))
            if b4 <= 0:
                return None
            m4 = rup(b4, 60)
        ms = []
        for n, cnt in [(5, n6), (6, n7), (7, n8), (8, n9)]:
            if cnt == 0:
                ms.append(Fraction(0))
            else:
                if cap and n >= 6:
                    bn = Fraction(1)
                else:
                    bn = classlaw_neg_mgf_q(n, jE, t_q) if var == 0 else (1 - quad_neg_deficit_q(var, n, t_q))
                if bn <= 0:
                    return None
                ms.append(rup(bn, 60))
        mgf = ((1 if n4 == 0 else pow_up_q(64, m4, n4)) *
               (1 if n6 == 0 else ms[0] ** n6) * (1 if n7 == 0 else ms[1] ** n7) *
               (1 if n8 == 0 else ms[2] ** n8) * (1 if n9 == 0 else ms[3] ** n9) *
               pow_up_q(64, mSm, M_sm))
        neg_raw = exp_up(t_q * thr, sM, 64) * mgf / (t_q * E_LOW_Q)
        if neg_raw >= best_ch['val']:
            return None
        negVal = rup_rel(neg_raw, 40)
        diff = Fraction(0) if mean_hi_q <= thr else mean_hi_q - thr
        val = rup_rel(diff + negVal, 40)
        if val >= best_ch['val']:
            return None
        ch = dict(mode=2, t=t_q, sM=sM, jE=jE, mSm=mSm, m4=m4, m6=ms[0], m7=ms[1], m8=ms[2], m9=ms[3],
                  negVal=negVal, val=val)
        return ch if check_chernoff_leaf_q(b, var, is_cap5, env, c, thr, is_hinge, ch) else None

    # Grid search + local refinement for mode 1.
    ym_max = max([VAR_MAX_FLT[var][n] for n in range(1, 5)] +
                 [(ym5_flt if (cap and n >= 6) else VAR_MAX_FLT[var][n])
                  for n, cnt in [(5, n6), (6, n7), (7, n8), (8, n9)] if cnt > 0])
    lo = flog(1e-5 / max(1e-9, ym_max))
    t_cap = min(200.0 / max(1e-9, ym_max), 64.0 / max(1e-6, thr_f), 1e5)
    hi = flog(max(fexp(lo) * 2.0, t_cap))
    b1_lt, b1_v = None, best_val
    for k in range(44):
        lt = lo + (hi - lo) * k / 43.0
        v = eval_mode1_flt(fexp(lt))
        if v < b1_v:
            b1_v = v; b1_lt = lt
    if b1_lt is not None:
        for step in (0.04, 0.005, 0.000625):
            center = b1_lt
            for k in range(-6, 7):
                lt = min(hi, center + step * k)
                v = eval_mode1_flt(fexp(lt))
                if v < b1_v:
                    b1_v = v; b1_lt = lt
        ch1 = make_exact_mode1(fexp(b1_lt))
        if ch1 is not None and ch1['val'] < best_ch['val']:
            best_ch = ch1; best_val = float(ch1['val'])

    # Grid search + refinement for mode 2 (cap max_neg_u <= 15.5 so jE <= 52 in Lean kernel!)
    if is_hinge and mean_hi_f > thr_f:
        law_ys = [1e-6]
        if var == 0:
            if n4 > 0:
                law_ys.append(float(Fraction(law_y(4, 0, 0)) * SC_LAW_Q))
            if n6 > 0:
                law_ys.append(float(Fraction(law_y(5, 0, 0)) * SC_LAW_Q))
            if not is_cap5:
                for n, cnt in [(6, n7), (7, n8), (8, n9)]:
                    if cnt > 0:
                        law_ys.append(float(Fraction(law_y(n, 0, 0)) * SC_LAW_Q))
        max_law_y = max(law_ys)
        t_cap2 = min(30.0 / max(1e-9, ym_max), 15.5 / max_law_y, 22.0 / max(1e-6, thr_f), 1e5)
        hi2 = flog(max(fexp(lo) * 2.0, t_cap2))
        b2_lt, b2_v = None, best_val
        for k in range(36):
            lt = lo + (hi2 - lo) * k / 35.0
            v = eval_mode2_flt(fexp(lt))
            if v < b2_v:
                b2_v = v; b2_lt = lt
        if b2_lt is not None:
            for k in range(13):
                lt = min(hi2, b2_lt - 0.25 + 0.5 * k / 12.0)
                v = eval_mode2_flt(fexp(lt))
                if v < b2_v:
                    b2_v = v; b2_lt = lt
            ch2 = make_exact_mode2(fexp(b2_lt))
            if ch2 is not None and ch2['val'] < best_ch['val']:
                best_ch = ch2; best_val = float(ch2['val'])

    return best_ch


def build_chernoff_exact(b: int, env, c, var: int, thr: Fraction, is_hinge: bool, is_cap5: bool = False):
    """Find best exact ChernoffCert (`.leaf` or 4-bucket `.split5`) verified by check_chernoff_q."""
    lf = build_chernoff_leaf_exact(b, env, c, var, is_cap5, thr, is_hinge)
    best = dict(kind='leaf', leaf=lf, val=lf['val'])
    if var == 0 and c[1] == 1 and c[2] == 0 and c[3] == 0 and c[4] == 0 and thr >= 0:
        c0 = (c[0], 0, 0, 0, 0)
        mean_c0 = cell_mean_hi_q(b, 0, env, c0)
        subs = []
        for w in range(4):
            yw = SPLIT5_YQ[w]
            if thr <= yw:
                val_w = rup((yw - thr) + mean_c0, 40) if is_hinge else Fraction(1)
                sw = dict(
                    mode=0, t=Fraction(0), sM=0, jE=0,
                    mSm=Fraction(0), m4=Fraction(0), m6=Fraction(0), m7=Fraction(0), m8=Fraction(0), m9=Fraction(0),
                    negVal=Fraction(0), val=val_w,
                )
            else:
                sw = build_chernoff_leaf_exact(b, env, c0, 0, False, thr - yw, is_hinge)
            subs.append(sw)
        comb = sum(Fraction(SPLIT5_WTS[w]) * subs[w]['val'] for w in range(4)) / Fraction(SPLIT5_DEN)
        val_sp = rup_rel(comb, 40)
        if val_sp < best['val']:
            sp = dict(kind='split5', subs=subs, val=val_sp)
            if check_chernoff_q(b, 0, is_cap5, env, c, thr, is_hinge, sp):
                best = sp
    return best


def build_hinge_table_exact(b: int, env, var: int, thr: Fraction, is_cap5: bool = False):
    certs = [build_chernoff_exact(b, env, c, var, thr, True, is_cap5=is_cap5) for c in env['cells']]
    return dict(thr=thr, certs=certs)


def build_prob_table_exact(b: int, env, var: int, thr: Fraction):
    certs = [build_chernoff_exact(b, env, c, var, thr, False, is_cap5=False) for c in env['cells']]
    return dict(thr=thr, certs=certs)


# Staircase rEff levels (all satisfy (K+1)*(2 - rEff) <= NB * rEff, i.e. rEff >= 36/1579 ≈ 0.0228).
R_GRID = (0.499, 0.498, 0.495, 0.492, 0.49, 0.485, 0.48, 0.47, 0.46, 0.45, 0.44, 0.42, 0.40, 0.38, 0.35, 0.32, 0.28, 0.24, 0.20, 0.16, 0.13, 0.10, 0.075, 0.055, 0.04, 0.03, 0.0235, 0.02285)
R_CAP_GRID = R_GRID


def build_delta_cands_exact(b: int, envD):
    """Build staircase delta candidates (cellIdx, rEff, pCut) across cells of envD."""
    cands = []
    r_vals = sorted(set(dyadic_near(r, 10) for r in R_GRID))
    for idx, c in enumerate(envD['cells']):
        p_nom = float(cell_mean_hi_q(b, 0, envD, c))
        if p_nom >= 2.35:
            continue
        for rEff in r_vals:
            if Fraction(K + 1) * (2 - rEff) > NB * rEff:
                continue
            pCut = build_chernoff_exact(b, envD, c, 0, 2 - rEff, False)
            if pCut['val'] >= 1:
                continue
            cands.append(dict(cellIdx=idx, rEff=rEff, pCut=pCut))
    return cands


def build_cert_for(b: int, N: int, qCut: int, d_exc: float = 2.6, d_del: float = 3.1,
                   min_pcell: float = 2e-7, verbose: bool = True, max_depth: int = 11,
                   kMax_exc: int = None, kMax_del: int = None, split_n4_exc=None, split_n4_del=None,
                   min_pcell_exc: float = None, use_exact_n6=None, fail_fast: bool = False):
    t0 = time.time()
    if split_n4_del is None:
        split_n4_del = ((0, 0, 0, 0), (1, 0, 0, 0)) if b == 30 else ()
    if split_n4_exc is None:
        split_n4_exc = ((1, 0, 0, 0),) if b == 30 else ()
    if min_pcell_exc is None:
        min_pcell_exc = max(min_pcell, 1e-9) if b == 30 else min_pcell
    if kMax_exc is None:
        kMax_exc = 23 if b == 20 else 22
    if kMax_del is None:
        kMax_del = 5 if b == 20 else 6
    if use_exact_n6 is None:
        use_exact_n6 = (b == 20)
    # Only the excess/mean estimates multiply the tail by 2^160. Delta is capped by bHi / 1561.
    envE = build_pois_env_exact(b, N, kMax_exc, d_exc, min_pcell_exc, split_n4_cells=split_n4_exc)
    envD = build_pois_env_exact(b, N, kMax_del, d_del, min_pcell, split_n4_cells=split_n4_del)
    exactN6 = build_exact_n6_exact(b, N, kMax_exc) if use_exact_n6 else None
    if verbose:
        print(f"[b={b} N={N}] envs built ({len(envE['cells'])}/{len(envD['cells'])} cells, "
              f"tail={float(envE['tail']):.3e}/{float(envD['tail']):.3e}, kMaxE={kMax_exc}, exactN6={use_exact_n6}) in {time.time()-t0:.1f}s", flush=True)

    # Build deltaCands and group by cell (sorted by ascending rEff)
    deltaCands = build_delta_cands_exact(b, envD)
    cands_by_cell = [[] for _ in envD['cells']]
    for j, dc in enumerate(deltaCands):
        keep_f = max(0.0, 1.0 - float(dc['pCut']['val']))
        if keep_f > 0.0:
            cands_by_cell[dc['cellIdx']].append((j, dc['rEff'], float(dc['rEff']), keep_f))
    for i in range(len(cands_by_cell)):
        cands_by_cell[i].sort(key=lambda x: x[1])
    if verbose:
        print(f"[b={b} N={N}] {len(deltaCands)} delta candidates in {time.time()-t0:.1f}s", flush=True)

    # Build paired nearTabs (hinge at P_1) & p1Tabs (prob tail at P_1)
    p1_thrs = [dyadic_near(thr_f, 8) for thr_f in
               [2.5, 3.5, 5.0, 7.0, 10.0, 12.0, 14.0, 15.0, 16.0, 17.0, 18.0, 19.0, 20.0, 22.0, 24.0, 28.0, 36.0, 48.0]]
    nearTabs = [build_hinge_table_exact(b, envE, 0, t) for t in p1_thrs]
    p1Tabs = [build_prob_table_exact(b, envE, 0, t) for t in p1_thrs]

    # Build excTabs for bStar values needed across uLo ∈ [1/S, qCut/S]
    # Exact cStar = 1 gives bStar = 2*S / (S + 2) which is valid for ALL xLo >= 1 via cStar <= 1!
    # For larger uLo, optimal bStar ≈ 1 + (-ln(1 - uLo)/uLo) ≈ 2 + uLo/2 + uLo^2/3!
    bStar_vals = [Fraction(2 * S_INT, S_INT + 2)]
    for u_pow in range(-14, 0):
        u_test = 2.0 ** u_pow
        if u_test < 0.9:
            c_opt = -flog1p(-u_test) / u_test  # ≈ 1 + u/2 + u^2/3
            # Back off slightly for expUp(s=14) rounding (error ≈ (u*c)^2 / 32768)
            c_safe = c_opt - (u_test * c_opt) / 20000.0 - 1e-6
            b_safe = 1.0 + c_safe
            q_val = rdown(dyadic_down(b_safe, 16), 16)
            if q_val > 2 and q_val not in bStar_vals:
                bStar_vals.append(q_val)
    for b_f in [2.001, 2.002, 2.003, 2.004, 2.005, 2.006, 2.007, 2.008, 2.009, 2.010, 2.011, 2.012, 2.014, 2.016, 2.018, 2.022, 2.028, 2.035, 2.05, 2.075, 2.11, 2.16, 2.23, 2.32, 2.45, 2.65]:
        q_val = dyadic_near(b_f, 12)
        if q_val not in bStar_vals:
            bStar_vals.append(q_val)
    # Resolve the switch between cover and probe near the binding peak.
    bStar_vals.extend(Fraction(2) + Fraction(i, 8192) for i in range(44, 112, 2))
    bStar_vals.extend(Fraction(2) + Fraction(i, 16384) for i in range(128, 152))
    bStar_vals.extend(Fraction(2) + Fraction(i, 65536) for i in range(550, 582))
    if b == 20:
        bStar_vals.extend(Fraction(2) + Fraction(i, 131072) for i in range(1132, 1158))
        bStar_vals.extend(Fraction(2) + Fraction(i, 262144) for i in range(2284, 2306))
    else:
        bStar_vals.extend(Fraction(2) + Fraction(i, 131072) for i in range(1114, 1142))
        bStar_vals.extend(Fraction(2) + Fraction(i, 262144) for i in range(2242, 2274))
    bStar_vals = sorted(set(bStar_vals))
    excTabs = [build_hinge_table_exact(b, envE, 0, bs, is_cap5=use_exact_n6) for bs in bStar_vals]
    if verbose:
        print(f"[b={b} N={N}] {len(excTabs)} excTabs, {len(nearTabs)} nearTabs, {len(p1Tabs)} p1Tabs in {time.time()-t0:.1f}s", flush=True)

    # Find the largest tested x_small where RouteOnlyA passes on [1, x_small].
    x_small = 1
    for xs in [2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 128]:
        uLo_s = Fraction(1, S_INT); uHi_s = Fraction(xs, S_INT)
        bLo_s = (1 - uLo_s) ** 2; bHi_s = (1 - Fraction(1, S_INT)) * (1 - uHi_s) ** 2
        iv_s = dict(xLo=1, xHi=xs, useBellman=False, useMulDelta=False, excIdx=0,
                    nearIdx=len(nearTabs), p1Idx=len(p1Tabs), bLo=bLo_s, bHi=bHi_s,
                    rCap=Fraction(0), jDel=0, candChoices=[])
        ok_s, _ = check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv_s)
        if ok_s:
            x_small = xs
        else:
            break
    # Use fixed endpoints before switching to geometric spacing up to qCut.
    grid_pts = [x_small, 1 << 136, 1 << 142, 1 << 145, 1 << 147]
    x_cur = grid_pts[-1]
    while x_cur < qCut:
        u_cur = x_cur / S_FLT
        if u_cur < 2 ** -10:
            step = 2.0 ** 0.5
        elif u_cur < 2 ** -5:
            step = 2.0 ** 0.125
        elif u_cur < 2 ** -3:
            step = 2.0 ** 0.25
        else:
            step = 2.0 ** 0.5
        x_nxt = min(qCut, int(round(x_cur * step)))
        if x_nxt <= x_cur:
            x_nxt = min(qCut, x_cur + 1)
        grid_pts.append(x_nxt)
        x_cur = x_nxt
    grid_pts = sorted(set(x for x in grid_pts if 1 <= x <= qCut))
    if grid_pts[-1] != qCut:
        grid_pts.append(qCut)

    # Turn into contiguous inclusive intervals [xLo, xHi]
    raw_ivs = []
    cur = 1
    for g in grid_pts:
        if g < cur:
            continue
        raw_ivs.append((cur, g))
        cur = g + 1
    assert raw_ivs[0][0] == 1 and raw_ivs[-1][1] == qCut

    # Precompute float tables for instant pre-scoring!
    cellP_E_f = [float(p) for p in envE['cellP']]
    cellM_E_f = [float(cell_mean_hi_q(b, 0, envE, c)) for c in envE['cells']]
    cellV_E_f = [float(cell_var_hi_q(b, 0, envE, c)) for c in envE['cells']]
    cellPLo_D_f = [float(p) for p in envD['cellPLo']]
    exc_h_f = [[float(ch['val']) for ch in et['certs']] for et in excTabs]
    exc_bStar_f = [float(et['thr']) for et in excTabs]
    if exactN6 is not None:
        n6_M_f = float(1 << b)
        n6_p6_f = float(exactN6['pBin6']); n6_p7_f = float(exactN6['pBin7']); n6_p8_f = float(exactN6['pBin8Ge'])
        n6_pr8_f = float(exactN6['price8Ge'])
        n6_mr_f = float(exactN6['meanRest'])
    near_h_sum_f = [sum(cellP_E_f[i] * float(nt['certs'][i]['val']) for i in range(len(cellP_E_f))) for nt in nearTabs]
    p1_h_sum_f = [sum(cellP_E_f[i] * float(pt['certs'][i]['val']) for i in range(len(cellP_E_f))) for pt in p1Tabs]
    tailE_f = float(envE['tail']); tailD_f = float(envD['tail'])
    meanP_E_f = float(envE['meanPTot']) / (1.0 - tailE_f)
    restProb_E_f = float(envE['restProb']); restP_E_f = float(envE['restP'])

    def solve_interval(xLo, xHi):
        uLo = Fraction(xLo, S_INT)
        uHi = Fraction(xHi, S_INT)
        uLo_f = xLo / S_FLT; uHi_f = xHi / S_FLT
        Msc = scan_mb(b)
        lmaxHi = lmax_b(b, xHi)
        denHi = S_Q - Fraction(xHi + (1 << 32) + (Msc - 1) * lmaxHi)
        lwHi = Fraction(2 * Msc - 1) / (Fraction(Msc) * denHi)
        pfLo = 1 - Fraction(1) / (S_Q - Fraction(xHi))
        wMinArg = Fraction(2 * xHi) / (S_Q - Fraction(xHi) - 1)
        wMinLo = Fraction(1) / exp_up(wMinArg, 10, 64)
        ccArg = Fraction(xHi * (V + 1)) / (S_Q - Fraction(V + 1))
        ccLo = Fraction(1) / exp_up(ccArg, 10, 64)
        covAQ = Fraction(N, 1 << b) + Fraction(xHi + (Msc - 1) * lmaxHi, S_INT)
        c1Q = Fraction(2) - Fraction(1, 1 << (H - b))
        l1Q = covAQ + uHi * c1Q

        # Exact bLo and bHi: max of Bernoulli (exact for tiny x) and expUp(s=14) (tight for large x)!
        bLo_ber = (1 - uLo) * (1 - uLo)
        bLo_exp = rdown((1 - uLo) / exp_up(Fraction(xLo) / (S_Q - 1), 14, 64), 56)
        bLo = bLo_ber if bLo_ber >= bLo_exp else bLo_exp
        bHi_ber = (1 - Fraction(1, S_INT)) * (1 - uHi) * (1 - uHi)
        bHi_exp = rdown((1 - Fraction(1, S_INT)) * (1 - uHi) / exp_up(Fraction(xHi) / (S_Q - 1), 14, 64), 56)
        bHi = bHi_ber if bHi_ber >= bHi_exp else bHi_exp

        # Pick best valid excIdx (float pre-score all valid excTabs, then check top 2 exactly!)
        valid_exc = []
        for idx, et in enumerate(excTabs):
            bs = et['thr']
            cs = bs / (1 - bs / S_Q) - 1
            if cs >= 0 and uLo * cs < 16 and (cs <= 1 or (1 - uLo) * exp_up(uLo * cs, 14, 64) <= 1):
                valid_exc.append(idx)
        assert valid_exc, f"No valid excTab for xLo={xLo}"

        bLoUb_f = (1.0 - uLo_f) * fexp(-uLo_f)
        exc_scores = []
        for idx in valid_exc:
            bs_f = exc_bStar_f[idx]
            ec = 0.0
            for i, p in enumerate(cellP_E_f):
                a0 = exc_h_f[idx][i] / (S_FLT - bs_f)
                lin = xLo * a0
                expB = -fexpm1(-lin) if lin < 50.0 else 1.0
                ec += p * min(lin, expB)
            er = min(bLoUb_f * restProb_E_f, uLo_f * restP_E_f)
            exc_rat_f = ((bLoUb_f * ec + er) / (1.0 - tailE_f)) / (2.0 * uLo_f)
            if exactN6 is not None:
                f6 = classlaw_exc_f(6, xLo, bs_f, n6_mr_f)
                f7 = classlaw_exc_f(7, xLo, bs_f, n6_mr_f)
                t8_f = min(bLoUb_f * n6_M_f * n6_p8_f, uLo_f * n6_pr8_f)
                exc_rat_f += (bLoUb_f * n6_M_f * (n6_p6_f * f6 + n6_p7_f * f7) + t8_f) / (2.0 * uLo_f)
            exc_scores.append((exc_rat_f, idx))
        exc_scores.sort()
        top_exc = [idx for _, idx in exc_scores[:2]]

        best_iv = None
        best_ok = False
        best_margin = Fraction(999)

        # Try pure RouteOnlyA on top 2 excTabs
        for excIdx in top_exc:
            iv = dict(xLo=xLo, xHi=xHi, useBellman=False, useMulDelta=False,
                      excIdx=excIdx, nearIdx=len(nearTabs), p1Idx=len(p1Tabs),
                      bLo=bLo, bHi=bHi, rCap=Fraction(0), jDel=0,
                      candChoices=[])
            ok, margin = check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv)
            if (ok and not best_ok) or (ok == best_ok and margin < best_margin):
                best_ok = ok; best_margin = margin; best_iv = iv
            if ok and margin < Fraction(-1, 200):
                return True, iv, margin

        if best_ok:
            return True, best_iv, best_margin
        if xLo < 2:
            return False, best_iv, best_margin

        # Float pre-score all Bellman combinations, then verify top 3 in exact Fraction!
        dcap = bHi / NB
        rCap_bp = min(Fraction(1, 2) * (1 - Fraction(1, S_INT)) * pfLo, pfLo * ccLo) - Fraction(3, NB)
        rCap_max_global = min(Fraction(1), rCap_bp)
        bLo_f = float(bLo); bHi_f = float(bHi); dcap_f = float(dcap); lwHi_f = float(lwHi)
        loss_f = (1.0 - bLo_f) / (2.0 * uLo_f)
        exc_best_f = exc_scores[0][0]
        gNew_f = (lwHi_f / 2.0) * (meanP_E_f * (1.0 + (K + 1) * dcap_f))
        p2_f = (uHi_f * lwHi_f / 2.0) * meanP_E_f

        tab_pairs = [(len(nearTabs), len(p1Tabs))] + [(pi, pi) for pi in range(len(p1Tabs))]
        r_grid = [dyadic_near(r, 10) for r in R_CAP_GRID]
        uHi1_f = (xHi - 1) / S_FLT
        covAQ_f = float(covAQ); c1Q_f = float(c1Q); l1Q_f = float(l1Q)
        covCells_f = sum(
            cellP_E_f[i] * min(1.0, (covAQ_f / 2.0 + uHi_f * c1Q_f / 6.0) * (uHi_f * cellM_E_f[i]) +
                               (uHi_f * uHi_f / 6.0) * (cellM_E_f[i] * cellM_E_f[i] + cellV_E_f[i]))
            for i in range(len(cellP_E_f))
        )
        covRat_f = ((covCells_f + restProb_E_f) / (1.0 - tailE_f)) / 2.0
        sCap_br1 = min(wMinLo * pfLo * bHi, wMinLo * pfLo * (1 - 3 * uHi)) - covAQ - uHi * (c1Q + 3) - 2 * dcap
        rCap_lim = min(rCap_max_global, rdown(sCap_br1 / bHi, 20)) if sCap_br1 > 0 else Fraction(0)

        @cache
        def delta(r):
            choices = []
            total = 0.0
            max_arg = 0.0
            for prob, group in zip(cellPLo_D_f, cands_by_cell):
                # Upper-right envelope in (rEff, keep) for rEff <= r: walk from largest rEff down.
                avail = [item for item in group if item[1] <= r]
                env_items = []
                best_k = 0.0
                for item in reversed(avail):
                    if item[3] > best_k:
                        env_items.append(item)
                        best_k = item[3]
                env_items.reverse()
                # Prune steps that contribute negligible gain (< 2e-5 of cell score) to keep kernel fast.
                kept = []
                prev_e = 0.0
                cell_sc = 0.0
                for idx_e, (j, rq, rf, kf) in enumerate(env_items):
                    arg = uHi1_f * NB * rf
                    ef = -fexpm1(-arg)
                    # Check if skipping this intermediate point loses <= 1e-6
                    if idx_e + 1 < len(env_items):
                        next_k = env_items[idx_e + 1][3]
                        if (ef - prev_e) * (kf - next_k) < 1e-6:
                            continue
                    if ef > prev_e and kf > 0.0:
                        cell_sc += (ef - prev_e) * kf
                        prev_e = ef
                        kept.append(j)
                        if arg > max_arg:
                            max_arg = arg
                choices.append(kept)
                total += prob * (bHi_f / NB) * cell_sc
            return total, max_arg, choices

        bell_cands = []
        if rCap_lim > 0:
            for ni, pi in tab_pairs:
                useTabs = ni < len(nearTabs) and pi < len(p1Tabs)
                p1Thr = p1Tabs[pi]['thr'] if useTabs else Fraction(0)
                if l1Q + uHi * p1Thr > wMinLo * pfLo * bHi:
                    continue
                if l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) > wMinLo * pfLo:
                    continue
                nh_f = ((near_h_sum_f[ni] + restP_E_f) / (1.0 - tailE_f)) if useTabs else meanP_E_f
                p1p_f = ((p1_h_sum_f[pi] + restProb_E_f) / (1.0 - tailE_f)) if useTabs else 1.0
                hRat_f = (uHi_f * nh_f + (l1Q_f + uHi_f * float(p1Thr)) * p1p_f) / 2.0
                for rCap_try in r_grid:
                    if rCap_try > rCap_lim:
                        continue
                    sCap_f = float(rCap_try) * bHi_f
                    dlbPois_f, max_arg, choices_raw = delta(rCap_try)
                    dcapRat_f = min(dcap_f / (2.0 * uLo_f), sCap_f / 2.0)
                    dlbPos_f = ((xLo - 1) / xLo) * (dlbPois_f / (2.0 * uHi1_f))
                    dlb_mul_f = dlbPos_f / (1.0 - tailD_f) - dcapRat_f * (tailD_f / (1.0 - tailD_f))
                    dlb_add_f = dlbPos_f - dcapRat_f * tailD_f
                    useMul = dlb_mul_f >= dlb_add_f
                    dlb_f = max(dlb_mul_f, dlb_add_f)
                    if dlb_f <= 0:
                        continue
                    tot_f = loss_f - dlb_f + exc_best_f + covRat_f + hRat_f + gNew_f + p2_f
                    bell_cands.append((tot_f, ni, pi, rCap_try, useMul, max_arg, choices_raw))

        bell_cands.sort(key=lambda z: z[0])
        for _, ni, pi, rCap_try, useMul, max_arg, choices_raw in bell_cands[:3]:
            jDel = max(8, min(40, int(math.ceil(3.2 * max_arg + 10))))
            for excIdx in top_exc[:1]:
                iv = dict(xLo=xLo, xHi=xHi, useBellman=True, useMulDelta=useMul,
                          excIdx=excIdx, nearIdx=ni, p1Idx=pi,
                          bLo=bLo, bHi=bHi, rCap=rCap_try, jDel=jDel,
                          candChoices=choices_raw)
                ok, margin = check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv)
                if (ok and not best_ok) or (ok == best_ok and margin < best_margin):
                    best_ok = ok; best_margin = margin; best_iv = iv
                if ok and margin < Fraction(-1, 500):
                    return True, iv, margin
        return best_ok, best_iv, best_margin

    # Refine around the maximum of the interval bound, not the entire budget grid.
    final_ivs = []
    worst_margin = Fraction(-999)
    worst_iv = None
    stack = [(xLo, xHi, 0) for xLo, xHi in reversed(raw_ivs)]
    while stack:
        xLo, xHi, depth = stack.pop()
        ok, iv, margin = solve_interval(xLo, xHi)
        if not ok and depth < max_depth and xLo >= (1 << 116) and xHi > xLo + 1:
            mid = int(math.isqrt(xLo * xHi))
            if fail_fast and depth <= 2:
                ok_pt, _, m_pt = solve_interval(mid, mid)
                if not ok_pt:
                    return None, float(m_pt), (mid, mid, None)
            if xLo < mid < xHi:
                stack.append((mid + 1, xHi, depth + 1))
                stack.append((xLo, mid, depth + 1))
                continue
        if not ok and fail_fast:
            return None, float(margin), (xLo, xHi, iv['useBellman'] if iv is not None else None)
        final_ivs.append((ok, iv, margin))
        if margin > worst_margin:
            worst_margin = margin; worst_iv = (xLo, xHi, iv['useBellman'] if iv is not None else None)

    all_ok = all(ok for ok, _, _ in final_ivs)
    if verbose:
        n_fail = sum(1 for ok, _, _ in final_ivs if not ok)
        print(f"[b={b} N={N}] {len(final_ivs)} intervals, all_ok={all_ok} (fails={n_fail}), "
              f"worst_margin={float(worst_margin):+.9g} at {worst_iv} ({time.time()-t0:.1f}s)", flush=True)
    if not all_ok:
        return None, float(worst_margin), worst_iv

    # Provably optimal interval-stabbing minimization of `excTabs`!
    # Each interval passes on a contiguous range [lo, hi] of excIdx; picking the minimum
    # hitting set of those intervals minimizes the number of UExc* kernel modules.
    ivs_only = [iv for _, iv, _ in final_ivs]
    exc_ranges = []
    for k_iv, iv in enumerate(ivs_only):
        hi = iv['excIdx']
        # Fast-path: check 0 first (passes for most easy intervals) and hi - 1 (fails for ultra-tight ones)
        if hi == 0:
            lo = 0
        else:
            iv['excIdx'] = 0
            if check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv)[0]:
                lo = 0
            else:
                iv['excIdx'] = hi - 1
                if not check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv)[0]:
                    lo = hi
                else:
                    l_bs, r_bs = 1, hi - 1
                    while l_bs < r_bs:
                        m_bs = (l_bs + r_bs) // 2
                        iv['excIdx'] = m_bs
                        if check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv)[0]:
                            r_bs = m_bs
                        else:
                            l_bs = m_bs + 1
                    lo = l_bs
        iv['excIdx'] = hi
        exc_ranges.append((lo, hi, k_iv))
    # Sort by right endpoint `hi` ascending and greedily stab!
    exc_ranges.sort(key=lambda t: (t[1], t[0]))
    chosen_exc = []
    for lo, hi, k_iv in exc_ranges:
        # Check if any already-chosen point in [lo, hi] works (prefer largest)
        iv = ivs_only[k_iv]
        stabbed = False
        for p in reversed(chosen_exc):
            if p < lo:
                break
            if p <= hi:
                iv['excIdx'] = p
                if check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv)[0]:
                    stabbed = True
                    break
        if not stabbed:
            iv['excIdx'] = hi
            if hi not in chosen_exc:
                chosen_exc.append(hi)
                chosen_exc.sort()
    used_exc = sorted(set(iv['excIdx'] for iv in ivs_only))
    exc_map = {old: new for new, old in enumerate(used_exc)}
    excTabs_p = [excTabs[i] for i in used_exc]

    # Also greedily minimize paired (nearIdx, p1Idx) tables (each pair costs 2 full cell tables!).
    # Try dropping each used p1 index (from least-used first) if every Bellman interval using it
    # still passes under one of the remaining used indices (or without tables).
    bell_ivs = [iv for iv in ivs_only if iv['useBellman'] and iv['nearIdx'] < len(nearTabs)]
    used_p1_set = sorted(set(iv['p1Idx'] for iv in bell_ivs))
    # Order candidates to drop by ascending usage count
    usage = {pi: sum(1 for iv in bell_ivs if iv['p1Idx'] == pi) for pi in used_p1_set}
    for pi_drop in sorted(used_p1_set, key=lambda x: usage[x]):
        alts = [x for x in used_p1_set if x != pi_drop] + [len(nearTabs)]
        affected = [iv for iv in bell_ivs if iv['p1Idx'] == pi_drop]
        reassigned = []
        can_drop = True
        for iv in affected:
            orig_n, orig_p = iv['nearIdx'], iv['p1Idx']
            found = None
            for alt in alts:
                iv['nearIdx'] = alt
                iv['p1Idx'] = alt
                if check_interval_q(b, N, envE, envD, exactN6, excTabs, nearTabs, p1Tabs, deltaCands, iv)[0]:
                    found = alt
                    break
            iv['nearIdx'], iv['p1Idx'] = orig_n, orig_p
            if found is None:
                can_drop = False
                break
            reassigned.append((iv, found))
        if can_drop:
            for iv, alt in reassigned:
                iv['nearIdx'] = alt
                iv['p1Idx'] = alt
            used_p1_set.remove(pi_drop)

    used_near = sorted(set(iv['nearIdx'] for iv in ivs_only if iv['useBellman'] and iv['nearIdx'] < len(nearTabs)))
    near_map = {old: new for new, old in enumerate(used_near)}
    nearTabs_p = [nearTabs[i] for i in used_near]

    used_p1 = sorted(set(iv['p1Idx'] for iv in ivs_only if iv['useBellman'] and iv['p1Idx'] < len(p1Tabs)))
    p1_map = {old: new for new, old in enumerate(used_p1)}
    p1Tabs_p = [p1Tabs[i] for i in used_p1]

    used_dc = sorted(set(j for iv in ivs_only if iv['useBellman'] for ch_list in iv['candChoices'] for j in ch_list))
    dc_map = {old: new for new, old in enumerate(used_dc)}
    deltaCands_p = [deltaCands[i] for i in used_dc]
    assert all(check_delta_cand_q(b, envD, dc) for dc in deltaCands_p)

    ivs_p = []
    for iv in ivs_only:
        iv2 = dict(iv)
        iv2['excIdx'] = exc_map[iv['excIdx']]
        if iv['useBellman'] and iv['nearIdx'] < len(nearTabs) and iv['p1Idx'] < len(p1Tabs):
            iv2['nearIdx'] = near_map[iv['nearIdx']]
            iv2['p1Idx'] = p1_map[iv['p1Idx']]
        else:
            iv2['nearIdx'] = len(nearTabs_p)
            iv2['p1Idx'] = len(p1Tabs_p)
        if iv['useBellman']:
            iv2['candChoices'] = [[dc_map[j] for j in ch_list] for ch_list in iv['candChoices']]
        else:
            iv2['candChoices'] = []
        ivs_p.append(iv2)

    # Full exact re-verification after pruning!
    cur = 1
    for iv in ivs_p:
        assert iv['xLo'] <= cur <= iv['xHi'], f"Cover gap at {cur} vs {iv['xLo']}..{iv['xHi']}"
        cur = iv['xHi'] + 1
        ok, _ = check_interval_q(b, N, envE, envD, exactN6, excTabs_p, nearTabs_p, p1Tabs_p, deltaCands_p, iv)
        assert ok, f"Pruned interval failed: {iv['xLo']}..{iv['xHi']}"
    assert qCut < cur

    cert = dict(
        b=b, N=N, qCut=qCut,
        envExc=envE, envDelta=envD, exactN6=exactN6,
        excTabs=excTabs_p, nearTabs=nearTabs_p, p1Tabs=p1Tabs_p,
        deltaCands=deltaCands_p, intervals=ivs_p,
    )
    if verbose:
        print(f"[b={b} N={N}] PRUNED & VERIFIED: excTabs={len(excTabs_p)}, nearTabs={len(nearTabs_p)}, "
              f"p1Tabs={len(p1Tabs_p)}, deltaCands={len(deltaCands_p)}, intervals={len(ivs_p)}", flush=True)
    return cert, float(worst_margin), worst_iv


# ---- Lean emitter ----

def fmt_q(x: Fraction) -> str:
    x = Fraction(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)"
    return f"(({x.numerator} : ℚ) / {x.denominator})"

def fmt_chernoff_leaf(ch) -> str:
    return (f"⟨{ch['mode']}, {fmt_q(ch['t'])}, {ch['sM']}, {ch['jE']}, "
            f"{fmt_q(ch['mSm'])}, {fmt_q(ch['m4'])}, {fmt_q(ch['m6'])}, {fmt_q(ch['m7'])}, "
            f"{fmt_q(ch['m8'])}, {fmt_q(ch['m9'])}, {fmt_q(ch['negVal'])}, {fmt_q(ch['val'])}⟩")

def fmt_chernoff(ch) -> str:
    if ch['kind'] == 'leaf':
        return f".leaf {fmt_chernoff_leaf(ch['leaf'])}"
    subs_s = " ".join(fmt_chernoff_leaf(s) for s in ch['subs'])
    return f".split5 {subs_s} {fmt_q(ch['val'])}"

def fmt_exact_n6(n6) -> str:
    if n6 is None:
        return "none"
    return (f"some {{\n"
            f"  pBin6 := {fmt_q(n6['pBin6'])}\n"
            f"  pBin7 := {fmt_q(n6['pBin7'])}\n"
            f"  pBin8Ge := {fmt_q(n6['pBin8Ge'])}\n"
            f"  meanRest := {fmt_q(n6['meanRest'])}\n"
            f"  price8Ge := {fmt_q(n6['price8Ge'])}\n"
            f"}}")

def fmt_ucell(c) -> str:
    n4s = "none" if c[0] is None else f"some {c[0]}"
    return f"({n4s}, {c[1]}, {c[2]}, {c[3]}, {c[4]})"

def fmt_env(env) -> str:
    cells_s = ", ".join(fmt_ucell(c) for c in env['cells'])
    pW_s = ", ".join(fmt_q(x) for x in env['pW'])
    pWLo_s = ", ".join(fmt_q(x) for x in env['pWLo'])
    cP_s = ", ".join(fmt_q(x) for x in env['cellP'])
    cPLo_s = ", ".join(fmt_q(x) for x in env['cellPLo'])
    return (f"{{\n"
            f"  kMax := {env['kMax']}\n"
            f"  mu := {fmt_q(env['mu'])}\n"
            f"  jExp := {env['jExp']}\n"
            f"  sExp := {env['sExp']}\n"
            f"  jTail := {env['jTail']}\n"
            f"  pW := [{pW_s}]\n"
            f"  pWLo := [{pWLo_s}]\n"
            f"  pSmHi := {fmt_q(env['pSmHi'])}\n"
            f"  pSmLo := {fmt_q(env['pSmLo'])}\n"
            f"  pSm3Hi := {fmt_q(env['pSm3Hi'])}\n"
            f"  pSm3Lo := {fmt_q(env['pSm3Lo'])}\n"
            f"  tail := {fmt_q(env['tail'])}\n"
            f"  cells := [{cells_s}]\n"
            f"  cellP := [{cP_s}]\n"
            f"  cellPLo := [{cPLo_s}]\n"
            f"  restProb := {fmt_q(env['restProb'])}\n"
            f"  meanPTot := {fmt_q(env['meanPTot'])}\n"
            f"  meanCTot := {fmt_q(env['meanCTot'])}\n"
            f"  restP := {fmt_q(env['restP'])}\n"
            f"  restC := {fmt_q(env['restC'])}\n"
            f"}}")

def fmt_hinge_tab(tab) -> str:
    cs = ",\n    ".join(fmt_chernoff(ch) for ch in tab['certs'])
    return f"{{\n  thr := {fmt_q(tab['thr'])}\n  certs := [\n    {cs}]\n}}"

def fmt_dc(dc) -> str:
    return (f"{{\n"
            f"  cellIdx := {dc['cellIdx']}\n"
            f"  rEff := {fmt_q(dc['rEff'])}\n"
            f"  pCut := {fmt_chernoff(dc['pCut'])}\n"
            f"}}")

def fmt_bintree(items, fmt_elem) -> str:
    n = len(items)
    if n == 0:
        return ".empty"
    if n == 1:
        return f"(.leaf {fmt_elem(items[0])})"
    half = n // 2
    return f"(.node {half} {fmt_bintree(items[:half], fmt_elem)} {fmt_bintree(items[half:], fmt_elem)})"

def fmt_iv(iv) -> str:
    chs = ", ".join("[" + ", ".join(str(j) for j in ch_list) + "]" for ch_list in iv['candChoices'])
    ub = "true" if iv['useBellman'] else "false"
    um = "true" if iv['useMulDelta'] else "false"
    return (f"{{\n"
            f"  xLo := {iv['xLo']}\n"
            f"  xHi := {iv['xHi']}\n"
            f"  useBellman := {ub}\n"
            f"  useMulDelta := {um}\n"
            f"  excIdx := {iv['excIdx']}\n"
            f"  nearIdx := {iv['nearIdx']}\n"
            f"  p1Idx := {iv['p1Idx']}\n"
            f"  bLo := {fmt_q(iv['bLo'])}\n"
            f"  bHi := {fmt_q(iv['bHi'])}\n"
            f"  rCap := {fmt_q(iv['rCap'])}\n"
            f"  jDel := {iv['jDel']}\n"
            f"  candChoices := [{chs}]\n"
            f"}}")


def emit_unified_lean(cert, out_dir: str, mod_prefix: str, tag: str, cover_info):
    """Emit parallelizable Lean modules under out_dir and a top-level file."""
    os.makedirs(out_dir, exist_ok=True)
    b = cert['b']; N = cert['N']; qCut = cert['qCut']

    # Helper to split list into chunks
    def chunks(lst, sz):
        return [lst[i:i + sz] for i in range(0, len(lst), sz)] or [[]]

    # One hinge table per module; the kernel checks each table in `HINGE_PARTS_CELLS`-cell ranges, one
    # declaration per range (`checkHingeCells`), and each interval module checks `IV_PER_DECL`-interval chunks
    # in separate declarations: the kernel frees its caches between declarations, so a module holds the
    # terms of fewer cells or intervals at once (peak memory), at no cost in time.
    exc_chunks = chunks(cert['excTabs'], 1)
    near_chunks = chunks(cert['nearTabs'], 1)
    p1_chunks = chunks(cert['p1Tabs'], 1)
    dc_chunks = chunks(cert['deltaCands'], 24)
    iv_chunks = chunks(cert['intervals'], IV_PER_DECL)
    iv_mods = chunks(list(range(len(iv_chunks))), IV_DECLS_PER_MODULE)
    n_cells = len(cert['envExc']['cells'])
    n_parts = max(1, -(-n_cells // HINGE_PARTS_CELLS))
    cell_parts = [(n_cells * i // n_parts, n_cells * (i + 1) // n_parts) for i in range(n_parts)]

    def make_cert_header(imports):
        return (
            ["module", ""] +
            [f"public import {m}" for m in imports] +
            ["", "@[expose] public section", "",
             "namespace leanSphincs.Security.Unified", "",
             "set_option maxRecDepth 1000000",
             "set_option maxHeartbeats 0",
             "set_option Elab.async false", ""]
        )

    def make_data_header(imports=("Proof.Checkers.Unified",)):
        return (
            ["module", ""] +
            [f"public import {m}" for m in imports] +
            ["", "@[expose] public section", "",
             "namespace leanSphincs.Security.Unified", "",
             "set_option exponentiation.threshold 512",
             "set_option maxRecDepth 1000000",
             "set_option maxHeartbeats 0", ""]
        )

    def hinge_lines(lst: str, var: int, n_tabs: int, is_prob: bool = False, is_cap5: bool = False):
        """The check of a table list `lst` (`var` 0 or 1) against `envExc`: by cell ranges for one table."""
        cap_arg = "" if is_prob else (" true" if is_cap5 else " false")
        chk_tab = "checkProbTable" if is_prob else "checkHingeTable"
        chk_cells = "checkProbCells" if is_prob else "checkHingeCells"
        chk_app = "checkProbCells_append" if is_prob else "checkHingeCells_append"
        chk_one = "probTables_one_of_cells" if is_prob else "hingeTables_one_of_cells"
        stmt = f"{lst}.all ({chk_tab} {D} {H} {b} {K} {A} {var}{cap_arg} envExc_{tag}) = true"
        if n_tabs != 1:
            return [f"theorem {lst}_ok : {stmt} := by decide +kernel"]
        tab = f"({lst}.getD 0 ⟨0, []⟩)"
        lines, pf = [], None
        for pi, (lo, hi) in enumerate(cell_parts):
            nm = f"{lst}_c{pi}"
            lines.append(f"theorem {nm} : {chk_cells} {D} {H} {b} {K} {A} {var}{cap_arg} envExc_{tag} {tab} {lo} {hi - lo} "
                         f"= true := by decide +kernel")
            pf = nm if pf is None else f"({chk_app} {pf} {nm})"
        lines += [
            f"theorem {lst}_ok : {stmt} :=",
            f"  {chk_one} {n_cells} (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            f"    {pf}",
        ]
        return lines

    # Keep the proof and the corresponding expression at logarithmic depth.
    def combine(parts, op):
        if len(parts) == 1:
            return parts[0]
        mid = len(parts) // 2
        return op(combine(parts[:mid], op), combine(parts[mid:], op))

    # 1. Parallel data modules (each checker imports only the small data slice it needs!)
    data_submods = []

    # 1a. UDataEnv.lean
    env_data_lines = make_data_header() + [
        f"def envExc_{tag} : PoisEnvCert :=\n{fmt_env(cert['envExc'])}\n",
        f"def envDelta_{tag} : PoisEnvCert :=\n{fmt_env(cert['envDelta'])}\n",
        f"def exactN6_{tag} : Option ExactN6Cert := {fmt_exact_n6(cert['exactN6'])}\n",
        "end leanSphincs.Security.Unified\n",
    ]
    with open(os.path.join(out_dir, "UDataEnv.lean"), "w") as f:
        f.write("\n".join(env_data_lines))
    data_submods.append(f"{mod_prefix}.UDataEnv")

    # 1b. UDataExc{g}.lean (4 excTabs per file so all elaborate in parallel)
    EXC_DATA_GROUP = 4
    exc_data_groups = chunks(list(range(len(exc_chunks))), EXC_DATA_GROUP)
    exc_to_data_mod = {}
    for gi, cis in enumerate(exc_data_groups):
        mname = f"UDataExc{gi}"
        full_m = f"{mod_prefix}.{mname}"
        data_submods.append(full_m)
        lines = make_data_header()
        for ci in cis:
            exc_to_data_mod[ci] = full_m
            body = ",\n".join(fmt_hinge_tab(t) for t in exc_chunks[ci])
            lines.append(f"def excTabs_{tag}_{ci} : List HingeTableCert := [\n{body}]\n")
        lines.append("end leanSphincs.Security.Unified\n")
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines))

    # 1c. UDataNear.lean (nearTabs + p1Tabs)
    near_data_lines = make_data_header()
    for ci, ch in enumerate(near_chunks):
        body = ",\n".join(fmt_hinge_tab(t) for t in ch)
        near_data_lines.append(f"def nearTabs_{tag}_{ci} : List HingeTableCert := [\n{body}]\n")
    near_concat = " ++ ".join(f"nearTabs_{tag}_{ci}" for ci in range(len(near_chunks)))
    near_data_lines.append(f"def nearTabs_{tag} : List HingeTableCert := {near_concat}\n")
    for ci, ch in enumerate(p1_chunks):
        body = ",\n".join(fmt_hinge_tab(t) for t in ch)
        near_data_lines.append(f"def p1Tabs_{tag}_{ci} : List HingeTableCert := [\n{body}]\n")
    p1_concat = " ++ ".join(f"p1Tabs_{tag}_{ci}" for ci in range(len(p1_chunks)))
    near_data_lines.append(f"def p1Tabs_{tag} : List HingeTableCert := {p1_concat}\n")
    near_data_lines.append("end leanSphincs.Security.Unified\n")
    with open(os.path.join(out_dir, "UDataNear.lean"), "w") as f:
        f.write("\n".join(near_data_lines))
    data_submods.append(f"{mod_prefix}.UDataNear")

    # 1d. UDataCands{g}.lean (12 dc_chunks per file)
    DC_DATA_GROUP = 12
    dc_data_groups = chunks(list(range(len(dc_chunks))), DC_DATA_GROUP)
    dc_to_data_mod = {}
    for gi, cis in enumerate(dc_data_groups):
        mname = f"UDataCands{gi}"
        full_m = f"{mod_prefix}.{mname}"
        data_submods.append(full_m)
        lines = make_data_header()
        for ci in cis:
            dc_to_data_mod[ci] = full_m
            body = ",\n".join(fmt_dc(dc) for dc in dc_chunks[ci])
            lines.append(f"def deltaCands_{tag}_{ci} : List DeltaCandCert := [\n{body}]\n")
        lines.append("end leanSphincs.Security.Unified\n")
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines))

    # 1e. UDataIvs{mi}.lean (1-to-1 with UIvs{mi})
    for mi, cis in enumerate(iv_mods):
        mname = f"UDataIvs{mi}"
        full_m = f"{mod_prefix}.{mname}"
        data_submods.append(full_m)
        lines = make_data_header()
        for ci in cis:
            body = ",\n".join(fmt_iv(iv) for iv in iv_chunks[ci])
            lines.append(f"def intervals_{tag}_{ci} : List IntervalCert := [\n{body}]\n")
        lines.append("end leanSphincs.Security.Unified\n")
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines))

    # 1f. UDataAux.lean (Precomputed UnifiedFastAux summaries for O(n) / O(log n) interval checking)
    envE_c = cert['envExc']
    envD_c = cert['envDelta']
    r_grid_aux = sorted(set(dc['rEff'] for dc in cert['deltaCands']))
    r_map_aux = {r: idx for idx, r in enumerate(r_grid_aux)}
    dc_leaves = [
        (dc['cellIdx'], r_map_aux[dc['rEff']], (1 - dc['pCut']['val']) if dc['pCut']['val'] <= 1 else Fraction(0))
        for dc in cert['deltaCands']
    ]
    exc_vals_s = ",\n  ".join(
        f"({fmt_q(t['thr'])}, [" + ", ".join(fmt_q(ch['val']) for ch in t['certs']) + "])"
        for t in cert['excTabs']
    )
    near_sums_s = ",\n  ".join(
        f"({fmt_q(t['thr'])}, {fmt_q(sum(p * ch['val'] for p, ch in zip(envE_c['cellP'], t['certs'])))})"
        for t in cert['nearTabs']
    )
    p1_sums_s = ",\n  ".join(
        f"({fmt_q(t['thr'])}, {fmt_q(sum(p * ch['val'] for p, ch in zip(envE_c['cellP'], t['certs'])))})"
        for t in cert['p1Tabs']
    )
    cov_info_s = ",\n  ".join(
        f"({fmt_q(p)}, {fmt_q(cell_mean_hi_q(b, 0, envE_c, c))}, {fmt_q(cell_var_hi_q(b, 0, envE_c, c))})"
        for p, c in zip(envE_c['cellP'], envE_c['cells'])
    )
    r_grid_s = ", ".join(fmt_q(r) for r in r_grid_aux)
    dc_tree_s = fmt_bintree(dc_leaves, lambda e: f"({e[0]}, {e[1]}, {fmt_q(e[2])})")
    aux_data_lines = make_data_header() + [
        f"def fastAux_excVals_{tag} : List (ℚ × List ℚ) := [\n  {exc_vals_s}]\n",
        f"def fastAux_dcTree_{tag} : BinTree (ℕ × ℕ × ℚ) := {dc_tree_s}\n",
        f"def fastAux_{tag} : UnifiedFastAux where\n"
        f"  nCellsE := {len(envE_c['cells'])}\n"
        f"  nCellsD := {len(envD_c['cells'])}\n"
        f"  dcLen := {len(cert['deltaCands'])}\n"
        f"  excVals := fastAux_excVals_{tag}\n"
        f"  nearSums := [\n  {near_sums_s}]\n"
        f"  p1Sums := [\n  {p1_sums_s}]\n"
        f"  covInfo := [\n  {cov_info_s}]\n"
        f"  rGrid := [{r_grid_s}]\n"
        f"  dcTree := fastAux_dcTree_{tag}\n",
        "end leanSphincs.Security.Unified\n",
    ]
    with open(os.path.join(out_dir, "UDataAux.lean"), "w") as f:
        f.write("\n".join(aux_data_lines))
    data_submods.append(f"{mod_prefix}.UDataAux")

    # 1g. UData.lean (tiny aggregator combining parallel data slices into cert_{tag})
    exc_concat = " ++ ".join(f"excTabs_{tag}_{ci}" for ci in range(len(exc_chunks)))
    dc_concat = " ++ ".join(f"deltaCands_{tag}_{ci}" for ci in range(len(dc_chunks)))
    iv_concat = combine([f"intervals_{tag}_{ci}" for ci in range(len(iv_chunks))],
                        lambda a, b: f"({a} ++ {b})")
    data_lines = make_data_header(data_submods) + [
        f"def excTabs_{tag} : List HingeTableCert := {exc_concat}\n",
        f"def deltaCands_{tag} : List DeltaCandCert := {dc_concat}\n",
        f"def intervals_{tag} : List IntervalCert := {iv_concat}\n",
        f"def cert_{tag} : UnifiedCert where\n"
        f"  qCut := {qCut}\n"
        f"  envExc := envExc_{tag}\n"
        f"  envDelta := envDelta_{tag}\n"
        f"  exactN6 := exactN6_{tag}\n"
        f"  excTabs := excTabs_{tag}\n"
        f"  nearTabs := nearTabs_{tag}\n"
        f"  p1Tabs := p1Tabs_{tag}\n"
        f"  deltaCands := deltaCands_{tag}\n"
        f"  intervals := intervals_{tag}\n",
        "end leanSphincs.Security.Unified\n",
    ]
    with open(os.path.join(out_dir, "UData.lean"), "w") as f:
        f.write("\n".join(data_lines))

    # 2. UEnv.lean (checkPoisEnv for envExc, envDelta, exactN6, checkIntervalsCover, checkFastAux)
    n6_stmt = f"(match exactN6_{tag} with | none => true | some n6 => checkExactN6 {D} {H} {b} {K} {A} {N} envExc_{tag}.kMax n6) = true"
    n6_pf = "rfl" if cert['exactN6'] is None else "by decide +kernel"
    env_lines = make_cert_header([f"{mod_prefix}.UData"]) + [
        f"theorem envExc_{tag}_ok : checkPoisEnv {D} {H} {b} {K} {A} {N} envExc_{tag} = true := by decide +kernel",
        f"theorem envDelta_{tag}_ok : checkPoisEnv {D} {H} {b} {K} {A} {N} envDelta_{tag} = true := by decide +kernel",
        f"theorem exactN6_{tag}_ok : {n6_stmt} := {n6_pf}",
        f"theorem cover_{tag}_ok : checkIntervalsCover {qCut} 1 intervals_{tag} = true := by decide +kernel",
        f"theorem fastAux_{tag}_ok : checkFastAux {D} {H} {b} {K} {A} envExc_{tag} envDelta_{tag} excTabs_{tag} nearTabs_{tag} p1Tabs_{tag} deltaCands_{tag} fastAux_{tag} = true := by decide +kernel",
        "",
        "end leanSphincs.Security.Unified",
    ]
    with open(os.path.join(out_dir, "UEnv.lean"), "w") as f:
        f.write("\n".join(env_lines) + "\n")

    submods = [f"{mod_prefix}.UData", f"{mod_prefix}.UEnv"]

    # 2b. UNear{ci}.lean
    for ci, ch in enumerate(near_chunks):
        mname = f"UNear{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = make_cert_header([f"{mod_prefix}.UDataEnv", f"{mod_prefix}.UDataNear"]) + hinge_lines(f"nearTabs_{tag}_{ci}", 0, len(ch)) + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 2c. UP1{ci}.lean
    for ci, ch in enumerate(p1_chunks):
        mname = f"UP1_{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = make_cert_header([f"{mod_prefix}.UDataEnv", f"{mod_prefix}.UDataNear"]) + hinge_lines(f"p1Tabs_{tag}_{ci}", 0, len(ch), is_prob=True) + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 3. UExc{ci}.lean
    has_n6 = cert['exactN6'] is not None
    for ci, ch in enumerate(exc_chunks):
        mname = f"UExc{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = make_cert_header([f"{mod_prefix}.UDataEnv", exc_to_data_mod[ci]]) + hinge_lines(f"excTabs_{tag}_{ci}", 0, len(ch), is_cap5=has_n6) + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 4. UCands{ci}.lean
    for ci in range(len(dc_chunks)):
        mname = f"UCands{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = make_cert_header([f"{mod_prefix}.UDataEnv", dc_to_data_mod[ci]]) + [
            f"theorem deltaCands_{tag}_{ci}_ok : deltaCands_{tag}_{ci}.all (checkDeltaCand {D} {H} {b} {K} {A} envDelta_{tag}) = true := by decide +kernel",
            "", "end leanSphincs.Security.Unified",
        ]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 5. UIvs{ci}.lean (using O(n) / O(log n) checkIntervalFast)
    for mi, cis in enumerate(iv_mods):
        mname = f"UIvs{mi}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = make_cert_header([f"{mod_prefix}.UDataEnv", f"{mod_prefix}.UDataAux", f"{mod_prefix}.UDataIvs{mi}"]) + [
            f"theorem intervals_{tag}_{ci}_ok : intervals_{tag}_{ci}.all (checkIntervalFast {D} {V} {H} {b} {K} {A} {N} envExc_{tag} envDelta_{tag} exactN6_{tag} fastAux_{tag}) = true := by decide +kernel"
            for ci in cis] + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 6. Combine in UCheck.lean (left-associative fold matching Lean's left-assoc `++`)
    def fold_append(names):
        res = names[0]
        for nm in names[1:]:
            res = f"(list_all_append {res} {nm})"
        return res

    exc_all_pf = fold_append([f"excTabs_{tag}_{ci}_ok" for ci in range(len(exc_chunks))])
    near_all_pf = fold_append([f"nearTabs_{tag}_{ci}_ok" for ci in range(len(near_chunks))])
    p1_all_pf = fold_append([f"p1Tabs_{tag}_{ci}_ok" for ci in range(len(p1_chunks))])
    dc_all_pf = fold_append([f"deltaCands_{tag}_{ci}_ok" for ci in range(len(dc_chunks))])
    iv_all_pf = combine([f"intervals_{tag}_{ci}_ok" for ci in range(len(iv_chunks))],
                        lambda a, b: f"(list_all_append {a} {b})")

    check_lines = ["module", ""] + [f"public import {m}" for m in submods] + [
        "", "@[expose] public section", "",
        "namespace leanSphincs.Security.Unified", "",
        "set_option maxHeartbeats 0", "",
        f"theorem cert_{tag}_ok : checkUnifiedCert {D} {V} {H} {b} {K} {A} {N} cert_{tag} = true :=",
        f"  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)",
        f"    envExc_{tag}_ok envDelta_{tag}_ok exactN6_{tag}_ok",
        f"    {exc_all_pf}",
        f"    {near_all_pf}",
        f"    {p1_all_pf}",
        f"    {dc_all_pf}",
        f"    cover_{tag}_ok",
        f"    (list_all_imp (checkInterval_of_fast fastAux_{tag}_ok) {iv_all_pf})",
        "", "end leanSphincs.Security.Unified",
    ]
    with open(os.path.join(out_dir, "UCheck.lean"), "w") as f:
        f.write("\n".join(check_lines) + "\n")
    return submods

# ---- Top-level wrappers (H30.lean, H30/B30.lean, H30/B20.lean, LifetimesH30.lean) ----

H30_TEXT = """module

public import Proof.Certificates.H30.B30
public import Proof.Certificates.H30.B20

/-! Certificates for the FORS lifetimes at 159 bits (generated by `scripts/certificates.py`, checked by the
kernel with `decide +kernel`): total height 30 (layers 20 + 5 + 5, top first; a key keeps the instances
`idx < 2^r`, `2^(r - 10)` leaves of the top layer), FORS with 17 trees of height 10, hash values of
20 bytes, WOTS+C of 40 chains of length 16. The levels of the checks count the adversary's own hash calls
and those of the final verification.

Each kept subtree is proved by the unified Monotone-Poissonization + Cell-Thinning + Bellman checker
(`checkUnifiedCert`, `Checkers/Unified.lean`):
- `H30/B30.lean` (`r = 30`, 33,981,680 signatures) covers the full budget range `1 ≤ x < 2^159` in a
  single unified certificate (`UCheck`, importing `UData`, `UEnv`, `UNear*`, `UP1_*`, `UExc*`,
  `UCands*`, `UIvs*`).
- `H30/B20.lean` (`r = 20`, 130,687 signatures) covers `1 ≤ x ≤ qCut` (`qCut ≈ 0.99 · 2^158`) in its unified
  certificate (`UCheck`) and closes `[qCut + 1, 2^159]` with one heavy cover (`HeavyCoverData`,
  `HeavyCover`, checked with cushion `K = 1`). -/
"""

B30_TEXT = """module

public import Proof.Certificates.H30.B30.UCheck
"""

B20_TEXT = """module

public import Proof.Certificates.H30.B20.UCheck
public import Proof.Certificates.H30.B20.HeavyCover
"""

LIFETIMES_H30_TEXT = """module

public import Proof.Own.Closing
public import Proof.Certificates.H30

@[expose] public section

/-! Proofs of the lifetimes at 159 bits of the key of height 30, at the adversary's own count: an adversary
that itself makes at most `q` hash calls forges with probability at most `(q + 902) / 2^159`, where 902 is the
900 hash calls of one verification and 2 (`SecurityBits`, `Rom/Game.lean`). Each theorem holds for every
`Params` with the key's fields and applies the unified Monotone-Poissonization + Cell-Thinning + Bellman
closing theorem of `Own/Closing.lean` to the certificates of `Certificates/H30.lean`. -/

namespace leanSphincs.LifetimesH30

open Security ForsPotential

/-- Every instance kept, 33,981,680 signatures. -/
theorem kept30_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 30) (hb : subtreeHeight = 30) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 900) (hN : signatureLimit = 33981680) :
    SecurityBits P 159 902 := by
  have h := @det_bitsUnifiedFull P hb0 160 40 30 30 17 10 33981680 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h30_b30 Unified.cert_h30_b30_ok (by decide)
  rwa [hV] at h

/-- The instances below 2^20 (2^10 of the 2^20 leaves of the top layer), 130,687 signatures. -/
theorem kept20_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 30) (hb : subtreeHeight = 20) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 900) (hN : signatureLimit = 130687) :
    SecurityBits P 159 902 := by
  have h := @det_bitsUnified P hb0 160 40 30 20 17 10 130687 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h30_b20 Unified.cert_h30_b20_ok [] [H0.coverh_h30_b20_0] H0.covers_h30_b20_ok
  rwa [hV] at h

end leanSphincs.LifetimesH30
"""


def _write_file(path: str, text: str) -> str:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    return path


def _run_unified_task(args):
    b, N, qCut, d_exc, d_del, min_pcell, out_dir, mod_prefix, tag = args
    t0 = time.time()
    cert, wm, _ = build_cert_for(b, N, qCut, d_exc=d_exc, d_del=d_del, min_pcell=min_pcell, verbose=True)
    assert cert is not None, f"Failed to build unified cert for b={b} N={N} (wm={wm})"
    submods = emit_unified_lean(cert, out_dir, mod_prefix, tag, None)
    return (f"unified b{b}", len(submods) + 1, time.time() - t0, wm)


def _run_heavy_task(args):
    b, N, qstart, out_dir, mod_prefix, tag = args
    t0 = time.time()
    paths = emit_heavy_cover(b, N, qstart, out_dir, mod_prefix, tag)
    return (f"heavy   b{b}", len(paths), time.time() - t0, 0.0)


def regen(root: str, jobs: int):
    """Regenerate every certificate file used by the build under `root`.

    Writes only the files it generates (never removes whole directories).
    """
    t0 = time.time()
    cert_root = os.path.join(root, "Proof", "Certificates", "H30")
    os.makedirs(cert_root, exist_ok=True)

    unified_tasks = []
    heavy_tasks = []
    for b, N, qCut, d_exc, d_del, min_pcell, has_heavy in PROFILES:
        sub = f"B{b}"
        out_dir = os.path.join(cert_root, sub)
        mod_prefix = f"Proof.Certificates.H30.{sub}"
        tag = f"h30_b{b}"
        unified_tasks.append((b, N, qCut, d_exc, d_del, min_pcell, out_dir, mod_prefix, tag))
        if has_heavy:
            heavy_tasks.append((b, N, qCut + 1, out_dir, mod_prefix, tag))

    n_tasks = len(unified_tasks) + len(heavy_tasks)
    results = []
    if jobs > 1 and n_tasks > 1:
        with ProcessPoolExecutor(max_workers=min(jobs, n_tasks)) as ex:
            futs = [ex.submit(_run_unified_task, t) for t in unified_tasks]
            futs += [ex.submit(_run_heavy_task, t) for t in heavy_tasks]
            for fut in futs:
                results.append(fut.result())
    else:
        for t in unified_tasks:
            results.append(_run_unified_task(t))
        for t in heavy_tasks:
            results.append(_run_heavy_task(t))

    _write_file(os.path.join(root, "Proof", "Certificates", "H30.lean"), H30_TEXT)
    _write_file(os.path.join(cert_root, "B30.lean"), B30_TEXT)
    _write_file(os.path.join(cert_root, "B20.lean"), B20_TEXT)
    _write_file(os.path.join(root, "Proof", "LifetimesH30.lean"), LIFETIMES_H30_TEXT)

    total_files = 4 + sum(n for _, n, _, _ in results)
    for label, n, dt, wm in results:
        extra = f" (wm={wm:+.9g})" if label.startswith("unified") else ""
        print(f"  {label}: {n} files in {dt:.1f}s{extra}", flush=True)
    print(f"written {total_files} files under {root} in {time.time() - t0:.1f}s wall", flush=True)


if __name__ == "__main__":
    argv = sys.argv[1:]
    jobs = os.cpu_count() or 1
    if "--jobs" in argv:
        i = argv.index("--jobs")
        jobs = int(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    if not argv:
        sys.exit(__doc__)
    cmd = argv[0]
    if cmd == "regen" and len(argv) <= 2:
        regen(argv[1] if len(argv) > 1 else ROOT, jobs)
    elif cmd == "probe" and len(argv) >= 3:
        b = int(argv[1])
        N = int(argv[2])
        qCut = int(argv[3]) if len(argv) > 3 else (1 << 156)
        d_exc = float(argv[4]) if len(argv) > 4 else 2.6
        d_del = float(argv[5]) if len(argv) > 5 else 3.1
        min_p = float(argv[6]) if len(argv) > 6 else 2e-7
        build_cert_for(b, N, qCut, d_exc=d_exc, d_del=d_del, min_pcell=min_p, verbose=True)
    else:
        sys.exit(__doc__)
