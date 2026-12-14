"""Deterministic pure-IEEE-754 float helpers and the heavy-cover generator for Proof/Certificates/H30/B20.

Used by `scripts/certificates.py` for:
  1. Pure-IEEE-754 elementary functions (`fexp`, `fexpm1`, `flog`, `flog1p`, `flog2`, `flgamma`, `fpow2`,
     `fpowi`, `two`, `nelder_mead`), which rely only on `+`, `-`, `*`, `/`, `floor`, `frexp`, and `ldexp` so
     parameter selection is identical across platforms.
  2. The single heavy cover (`[qCut + 1, 2^159]`) that closes the top half-octave of `b = 20` (`N = 130,687`)
     in `Proof/Certificates/H30/B20/HeavyCoverData.lean` and `HeavyCover.lean`.

Dependencies: Python 3.12+ and numpy (numpy is used only in `fexp_np` / `flog_np` inside `JModel`).
"""
from fractions import Fraction as Fr
import math
import os
import sys

assert sys.version_info >= (3, 12)      # the builtin sum of floats is Neumaier's (fsum_like)

# ---------------- deterministic floats ----------------
#
# Floats choose parameters, so they decide what is generated. The functions below use only +, -, *, /, floor,
# frexp and ldexp, in the same order on a float and on a numpy array: the files are the same on every platform.

LN2 = 0.6931471805599453
LN2_HI, LN2_LO = 0.6931471803691238, 1.9082149292705877e-10      # LN2_HI has 32 trailing zero bits: k LN2_HI is exact
INV_LN2 = 1.4426950408889634
SQRT_HALF = 0.7071067811865476
HALF_LOG_2PI = 0.9189385332046727

def fexp(x):
    """exp(x)"""
    if x > 709.0: return math.inf
    if x < -745.0: return 0.0
    k = math.floor(x * INV_LN2 + 0.5)
    r = (x - k * LN2_HI) - k * LN2_LO
    p = 1.0
    for i in range(14, 0, -1): p = 1.0 + r * p / i
    return math.ldexp(p, k)

def fexpm1(x):
    """exp(x) - 1, avoiding cancellation near 0"""
    if -1e-4 < x < 1e-4:
        p = 1.0
        for i in range(8, 1, -1): p = 1.0 + x * p / i
        return x * p
    return fexp(x) - 1.0

def fexp_np(x):
    """fexp on an array (entries in [-745, 709]), bit for bit"""
    import numpy as np
    k = np.floor(x * INV_LN2 + 0.5)
    r = (x - k * LN2_HI) - k * LN2_LO
    p = np.ones_like(r)
    for i in range(14, 0, -1): p = 1.0 + r * p / i
    return np.ldexp(p, k.astype(np.int64))

def flog(x):
    """log(x), x > 0"""
    m, e = math.frexp(x)
    if m < SQRT_HALF: m, e = 2.0 * m, e - 1
    s = (m - 1.0) / (m + 1.0)
    z = s * s
    p = 0.0
    for i in range(27, 0, -2): p = p * z + 1.0 / i
    return e * LN2_HI + (2.0 * s * p + e * LN2_LO)

def flog_np(x):
    """flog on an array, bit for bit"""
    import numpy as np
    m, e = np.frexp(x)
    low = m < SQRT_HALF
    m, e = np.where(low, 2.0 * m, m), np.where(low, e - 1, e)
    s = (m - 1.0) / (m + 1.0)
    z = s * s
    p = np.zeros_like(s)
    for i in range(27, 0, -2): p = p * z + 1.0 / i
    return e * LN2_HI + (2.0 * s * p + e * LN2_LO)

def flog1p(x):
    u = 1.0 + x
    return x if u == 1.0 else flog(u) * x / (u - 1.0)

def flog2(x): return flog(x) / LN2

def flgamma(x):
    """log Gamma(x), x >= 1 (Stirling's series from 16 on)"""
    x, a = float(x), 0.0
    while x < 16.0:
        a += flog(x)
        x += 1.0
    r = 1.0 / (x * x)
    return (x - 0.5) * flog(x) - x + HALF_LOG_2PI + (1.0 / 12 - r * (1.0 / 360 - r * (1.0 / 1260 - r / 1680))) / x - a

def fpow2(x):
    """2^x"""
    k = math.floor(x)
    return math.ldexp(fexp((x - k) * LN2), k)

def fpowi(x, k):
    """x^k for an integer k >= 1, by multiplications in a fixed order"""
    r = x
    for _ in range(k - 1): r = r * x
    return r

def two(e): return math.ldexp(1.0, e)       # 2^e, e an integer

def nelder_mead(f, x0, maxiter=4000, xatol=1e-6, fatol=1e-13):
    """Nelder and Mead's simplex search from x0 (a list), with the steps and the stopping rule of
    scipy.optimize.minimize(method='Nelder-Mead'): (the least value found, its point). The simplex is sorted by a
    stable sort and its sums are taken in order."""
    n = len(x0)
    sim = [list(x0)]
    for k in range(n):
        y = list(x0)
        y[k] = 1.05 * y[k] if y[k] != 0 else 0.00025
        sim.append(y)
    fs = [f(x) for x in sim]
    def order():
        idx = sorted(range(n + 1), key=lambda i: fs[i])
        sim[:], fs[:] = [sim[i] for i in idx], [fs[i] for i in idx]
    def along(xbar, t):         # xbar + t (xbar - worst)
        return [(1 + t) * xbar[j] - t * sim[-1][j] for j in range(n)]
    order()
    for _ in range(maxiter):
        if (max(abs(sim[i][j] - sim[0][j]) for i in range(1, n + 1) for j in range(n)) <= xatol
                and max(abs(fs[0] - fs[i]) for i in range(1, n + 1)) <= fatol):
            break
        xbar = []
        for j in range(n):
            a = 0.0
            for i in range(n): a = a + sim[i][j]
            xbar.append(a / n)
        xr = along(xbar, 1.0)
        fxr = f(xr)
        shrink = False
        if fxr < fs[0]:
            xe = along(xbar, 2.0)
            fxe = f(xe)
            sim[-1], fs[-1] = (xe, fxe) if fxe < fxr else (xr, fxr)
        elif fxr < fs[-2]:
            sim[-1], fs[-1] = xr, fxr
        elif fxr < fs[-1]:
            xc = along(xbar, 0.5)
            fxc = f(xc)
            if fxc <= fxr: sim[-1], fs[-1] = xc, fxc
            else: shrink = True
        else:
            xcc = along(xbar, -0.5)
            fxcc = f(xcc)
            if fxcc < fs[-1]: sim[-1], fs[-1] = xcc, fxcc
            else: shrink = True
        if shrink:
            for i in range(1, n + 1):
                sim[i] = [sim[0][j] + 0.5 * (sim[i][j] - sim[0][j]) for j in range(n)]
                fs[i] = f(sim[i])
        order()
    return fs[0], sim[0]

def ilog2(x): return math.frexp(x)[1] - 1   # floor(log2(x)), exact

def clog2(x):                               # ceil(log2(x)), exact
    m, e = math.frexp(x)
    return e - 1 if m == 0.5 else e

# ---------------- exact helpers (Base/SplitCert.lean) ----------------

def rdown(x, P): return Fr((x.numerator * 2 ** P) // x.denominator, 2 ** P)
def rup(x, P): return Fr(-((-x.numerator * 2 ** P) // x.denominator), 2 ** P)

def sqUp(P, s, x):
    for _ in range(s):
        x = rup(x * x, P)
    return x

def expUp(u, s, P): return sqUp(P, s, rup(1 / (1 - u / 2 ** s), P))

def expLow(u, J, P):
    j, t, acc = 0, Fr(1), Fr(0)
    for _ in range(J):
        t, acc = rdown(t * u / (j + 1), P), acc + t
        j += 1
    return acc + t

ELOW = Fr(27182818283, 10 ** 10)

# ---------------- scheme constants (leanSPHINCS H=30) ----------------

N_BYTES = 20
D = 8 * N_BYTES
LAYERS = (20, 5, 5)
TOP, TOTAL = LAYERS[0], sum(LAYERS)
KQ = Fr(1, 2 ** TOTAL)
FK, FA = 17, 10
CUSHION = 1

def slackOf(D):
    """the exponent of the slack term (x + K + N) / 2^slackOf(D) of the checks (H0.slackOf, Checkers/Levels.lean)"""
    return min(D + 72, 254)

def betaWQ(qb): return Fr(2 * (2 ** D - qb) + 1, 2 ** (2 * D))

# ---------------- the moment tables ----------------

# The moment tables are the closed forms of the FORS moments (CoverBound/MomentBounds.lean), with the
# numerators over 2^128 the Lean kernel computes (p1N, p2N; CoverBound/MomentTable.lean reads no literal).

def cdiv(x, y):
    """ceil(x / y) for y > 0 (cdiv on ℕ, cdivZ on ℤ)"""
    return -((-x) // y)

def p1N(a, n):
    """the numerator of the bound of Ψ1(n) over 2^128 (p1N)"""
    A = 2 ** a
    return cdiv(2 ** 128 * (A ** n - (A - 1) ** n), A ** n)

def z2N(a, n):
    """the exact numerator of Ψ2(n) over A^(n+1) (z2N)"""
    A = 2 ** a
    return A ** (n + 1) - 2 * A * (A - 1) ** n + (A - 1) ** n + (A - 1) * (A - 2) ** n

def p2N(a, n):
    """the numerator of the bound of Ψ2(n) over 2^128 (p2N, an `Int.toNat`)"""
    return max(0, cdiv(2 ** 128 * z2N(a, n), (2 ** a) ** (n + 1)))

def moment_tabs(a):
    """P1tab, P2tab for trees of height a, n <= NMAX = 255 (CoverBound/MomentTable.lean)"""
    return ([Fr(p1N(a, n), 2 ** 128) for n in range(NMAX + 1)],
            [Fr(p2N(a, n), 2 ** 128) for n in range(NMAX + 1)])

NMAX = 255   # the moment tables cover n <= NMAX

_TABS = {}

def moment_tables(a):
    """moment_tabs(a), computed once per tree height"""
    if a not in _TABS:
        _TABS[a] = moment_tabs(a)
        assert all(len(x) == NMAX + 1 for x in _TABS[a])
    return _TABS[a]

P1, P2 = moment_tables(FA)

def getD(lst, n): return lst[n] if 0 <= n < len(lst) else Fr(0)

# ---------------- the Poisson table (CoverBound/HTermCertificate.lean) ----------------

class PoisT:
    def __init__(self, m, P, J, pm):
        self.m, self.P, self.J, self.pm = m, P, J, pm
        self.mu = Fr(m, 2 ** 64)
        self.n1 = len(pm) - 2
        self.r = self.mu / (self.n1 + 2)
    def pb(self, n): return Fr(self.pm[n] if 0 <= n < len(self.pm) else 0, 2 ** self.P)

def scanMb(b): return 2 ** (TOTAL - b)
def lmaxB(b, q): return 65 * ((q + 64 * scanMb(b) - 1) // (64 * scanMb(b))) + 2 ** 15
def denB(b, q): return 2 ** D - (q + 2 ** 32 + (scanMb(b) - 1) * lmaxB(b, q))
def fair_ok(b, q): return q + 2 ** 32 + (scanMb(b) - 1) * lmaxB(b, q) + (2 * scanMb(b) - 1) <= 2 ** D
def rate_of(b, N, qtop): return Fr(N, 2 ** b) + Fr((2 * scanMb(b) - 1) * qtop, scanMb(b) * denB(b, qtop) * 2 ** b)

def denHB(b, q): return 2 ** D - (q // 2 + (scanMb(b) - 1) * lmaxB(b, q))
def fairH_ok(b, q): return q // 2 + (scanMb(b) - 1) * lmaxB(b, q) + (2 * scanMb(b) - 1) <= 2 ** D
def rateH_of(b, N, qtop): return Fr(N + 1, 2 ** b) + Fr((2 * scanMb(b) - 1) * qtop, scanMb(b) * denHB(b, qtop) * 2 ** b)
def checkRateH(b, N, qtop, t): return fairH_ok(b, qtop) and rateH_of(b, N, qtop) <= t.mu

def fill_poisT(m, P, J, n1):
    """the table of rate m / 2^64 from its scalars (poisOf, Certificates/Build.lean, is given pm[0])"""
    x = Fr(2 ** P) / expLow(Fr(m, 2 ** 64), J, P)
    pm = [-((-x.numerator) // x.denominator)]
    for n in range(n1 + 1):
        d = (n + 1) * 2 ** 64
        pm.append((pm[-1] * m + (d - 1)) // d)
    return PoisT(m, P, J, pm)

def make_poisT(b, N, qtop, n1=150, P=220, heavy=False):
    assert fairH_ok(b, qtop) if heavy else fair_ok(b, qtop)
    num = (rateH_of(b, N, qtop) if heavy else rate_of(b, N, qtop)) * 2 ** 64
    m = -((-num.numerator) // num.denominator)
    J = int(float(Fr(m, 2 ** 64)) + 14 * math.sqrt(float(Fr(m, 2 ** 64))) + 60)
    return fill_poisT(m, P, J, n1)

def checkPT(t):
    if not len(t.pm) >= 2: return False
    if not Fr(2 ** t.P) <= t.pm[0] * expLow(t.mu, t.J, t.P): return False
    for n in range(len(t.pm) - 1):
        if not t.pm[n] * t.m <= t.pm[n + 1] * ((n + 1) * 2 ** 64): return False
    return t.r < 1

def checkRate(b, N, qtop, t):
    return fair_ok(b, qtop) and rate_of(b, N, qtop) <= t.mu

def checkLeaf(tab, J):
    if not len(tab) >= 2: return False
    if not tab[0] >= 0: return False
    for n in range(len(tab) - 1):
        if not tab[n] <= tab[n + 1]: return False
    for n in range(len(tab) - 2):
        if not 2 * tab[n + 1] <= tab[n] + tab[n + 2]: return False
    return tab[-1] - tab[-2] <= J

def tailSum(t, tab, J):
    r = t.r
    return sum((t.pb(n) * tab[n] for n in range(t.n1 + 1)), Fr(0)) + \
        t.pb(t.n1 + 1) * (tab[t.n1] / (1 - r) + J / (1 - r) ** 2)

def convexify(xs):
    h = [xs[0]]
    for n in range(1, len(xs)):
        if n == 1: h.append(max(xs[1], h[0]))
        else: h.append(max(xs[n], 2 * h[-1] - h[-2]))
    return h

# ---------------- options (CoverBound/HTermOption.lean) ----------------

class OptF:
    kind = 'F'

def gBound(o, n): return min(KQ * getD(P1, n) ** FK, KQ ** 2 * getD(P2, n) ** FK / (4 * o.c1))
def hBound(o, n): return min(o.eC - 1, o.th * KQ * getD(P1, n) ** FK + o.A2 * KQ ** 2 * getD(P2, n) ** FK)

def optB(b, t, o):
    return 2 ** b * o.Eg + sqUp(t.P, b, 1 + o.Ee) / (expLow(o.th * o.cthr, t.J, t.P) * ELOW * o.th)

def checkOptF(b, t, o):
    n1 = t.n1
    if not (0 < o.c1 and 0 < o.th and 0 <= o.cthr and o.th * o.c1 < 2 ** o.s): return False
    if not expUp(o.th * o.c1, o.s, t.P) <= o.eC: return False
    if not (o.eC - 1 - o.th * o.c1) / o.c1 ** 2 <= o.A2: return False
    if not (n1 <= NMAX and len(o.gt) == n1 + 1 and len(o.ht) == n1 + 1): return False
    if not (checkLeaf(o.gt, o.Jg) and checkLeaf(o.ht, o.Jh)): return False
    for n in range(n1 + 1):
        if not gBound(o, n) <= o.gt[n]: return False
        if not hBound(o, n) <= o.ht[n]: return False
    if not KQ <= o.gt[n1] + o.Jg: return False
    if not o.eC - 1 <= o.ht[n1] + o.Jh: return False
    if not tailSum(t, o.gt, o.Jg) <= o.Eg: return False
    if not tailSum(t, o.ht, o.Jh) <= o.Ee: return False
    if not optB(b, t, o) <= o.B: return False
    return 0 <= o.Eg and 0 <= o.Ee

PG = 64

def fill_opt(b, t, c1, th, s, cthr):
    """the option from its scalars (buildOptD, Certificates/BuildLevels.lean)"""
    o = OptF()
    o.c1, o.th, o.s, o.cthr = c1, th, s, cthr
    n1 = t.n1
    o.eC = expUp(th * c1, s, t.P)
    o.A2 = rup((o.eC - 1 - th * c1) / c1 ** 2, 2 * 127 + PG)
    gs = [gBound(o, n) for n in range(n1 + 1)]
    hs = [hBound(o, n) for n in range(n1 + 1)]
    o.gt = convexify([rup(x, D + 63) for x in gs])
    o.ht = convexify([rup(x, PG + 64) for x in hs])
    o.Jg = max(o.gt[-1] - o.gt[-2], KQ - o.gt[-1], Fr(0))
    o.Jh = max(o.ht[-1] - o.ht[-2], o.eC - 1 - o.ht[-1], Fr(0))
    o.Eg = rup(tailSum(t, o.gt, o.Jg), D + 63 + 2 * b)
    o.Ee = rup(tailSum(t, o.ht, o.Jh), PG + 2 * b)
    o.B = rup(optB(b, t, o), D + 63)
    return o

class FModel:
    """float model in units 2^-(D - 1)"""
    def __init__(self, t):
        self.mu = float(t.mu)
        n1 = t.n1
        self.ps = [fexp(-self.mu + n * flog(self.mu) - flgamma(n + 1)) if n > 0 else fexp(-self.mu)
                   for n in range(n1 + 1)]
        self.m1 = [two(D - 1 - TOTAL) * fpowi(float(P1[n]), FK) for n in range(n1 + 1)]
        self.m2 = [two(2 * (D - 1 - TOTAL)) * fpowi(float(P2[n]), FK) for n in range(n1 + 1)]
    def best(self, L, c):
        """the grid minimum of the float bound over (c1, th): (value, c1, th); the sums over n are vectorized
        across th (fsum_like reproduces the builtin sum)"""
        import numpy as np
        if not hasattr(self, '_arr'):
            self._arr = [np.array(x) for x in (self.ps, self.m1, self.m2)]
        best = (1e300, None, None)
        for f in [0.3 + 0.05 * i for i in range(15)]:
            c1 = f * c
            ths = []
            for e in range(-32, 400, 2):
                th = fpow2(e / 16)
                if th * c1 > 600: break
                ths.append(th)
            if not ths: continue
            eh = sum(p * min(a, b2 / (4 * c1)) for p, a, b2 in zip(self.ps, self.m1, self.m2))
            E = [fexp(th * c1) for th in ths]
            A = np.array([(E[i] - 1 - th * c1) / (c1 * c1) for i, th in enumerate(ths)])
            E, TH = np.array(E), np.array(ths)
            ps, m1, m2 = self._arr
            ee = fsum_like(ps[n] * np.where(1 + TH * m1[n] + A * m2[n] < E, 1 + TH * m1[n] + A * m2[n], E)
                           for n in range(len(ps)))
            for th, eev in zip(ths, ee.tolist()):
                v = L * flog(eev) - th * c - 1 - flog(th)
                v = L * eh + fexp(min(v, 700))
                if v < best[0]: best = (v, c1, th)
        return best

def dyadic_down(x, bits):
    e = ilog2(x) - bits
    return Fr(math.floor(math.ldexp(x, -e))) * Fr(2) ** e

def dyadic(x, bits=24):
    e = ilog2(x) - bits
    return Fr(round(math.ldexp(x, -e))) * Fr(2) ** e

def make_optF(b, t, fm, cthr):
    """an option of one Chernoff factor at the exact threshold cthr (absolute units)"""
    L = 2 ** b
    H, c1s, ths = fm.best(L, float(cthr * 2 ** (D - 1)))
    c1 = dyadic(c1s, 24) * Fr(1, 2 ** (D - 1))
    th = dyadic(ths, 24) * 2 ** (D - 1)
    u = float(th * c1)
    s = max(0, clog2(u + 1e-300) + 12)
    o = fill_opt(b, t, c1, th, s, cthr)
    o.seed = (c1s, ths)
    return o, H

# ---------------- the option of the split by big indices (CoverBound/HTermOptionJ.lean) ----------------

# An option OptJ: the cap c1, the Chernoff parameters th = [th_0, ..., th_m], the threshold cthr, s squarings, the
# big-index count nb (c2 = U(nb) = nb^k / 2^(H + a k) <= c1), the counts nx read through the class law with
# overflow T, and the bound B = BJ. This mirrors HTermOptionJ.lean in integers; checkOptJ evaluates it directly.

M_TERMS = 2          # m: the terms j = 0..m of the split
TCL = 8              # T: the overflow of the class law
NX_LEN = 5           # nx = nb, ..., nb + NX_LEN - 1

def sqUpN(P, s, x):
    for _ in range(s):
        x = (x * x + (2 ** P - 1)) // 2 ** P
    return x

def expUpN(un, ud, s, P):
    d = 2 ** s * ud
    assert un < d
    return sqUpN(P, s, (2 ** P * d + (d - un - 1)) // (d - un))

def expQN(u, s, P):
    u = Fr(u)
    assert u >= 0
    return expUpN(u.numerator, u.denominator, s, P)

def expAtN(th, cap, E, Y, s, P):
    th, cap = Fr(th), Fr(cap)
    return expUpN(th.numerator * min(Y * cap.denominator, cap.numerator * 2 ** E), th.denominator * 2 ** E * cap.denominator, s, P)

def chooseF(n, r): return math.factorial(n) // (math.factorial(r) * math.factorial(n - r))

def descF(A, n):
    out = 1
    for i in range(n): out *= A - i
    return out

_LAWZ = {}

def lawZ(k, a, n, T):
    """the classes (w, v), v <= w < T, as (lawWt, lawY), and the overflow ((2^a)^(n k) - lawMass, lawY k n T 0)"""
    key = (k, a, n, T)
    if key not in _LAWZ:
        A = 2 ** a
        W0 = descF(A, n)
        W1 = n * (n - 1) // 2 * descF(A, n - 1)
        W2 = A ** n - W0 - W1
        assert W2 >= 0
        sts = []
        for w in range(T):
            for v in range(w + 1):
                wt = chooseF(k, w) * chooseF(w, v) * W0 ** (k - w) * W1 ** (w - v) * W2 ** v
                sts.append((wt, n ** (k - w) * (n - 1) ** (w - v) * (n - 2) ** v))
        mass = sum(wt for wt, _ in sts)
        over = A ** (n * k) - mass
        assert over >= 0
        _LAWZ[key] = (sts, (over, n ** (k - T) * (n - 1) ** T))
    return _LAWZ[key]

def lawSumN(k, a, n, T, f):
    sts, (over, Yo) = lawZ(k, a, n, T)
    return sum(wt * f(Y) for wt, Y in sts) + over * f(Yo)

class OptJ:
    kind = 'J'

def c2Q(nb): return Fr(nb ** FK, 2 ** (TOTAL + FA * FK))

def optJ_m(o): return len(o.th) - 1

def capQ(o, j): return c2Q(o.nb) if j < optJ_m(o) else o.c1

def tabJ(n1, f):
    return convexify([f(n) for n in range(n1 + 1)])

def leafJ(n1, tab, cap):
    return max(tab[n1] - tab[n1 - 1], cap - tab[n1], Fr(0))

def fill_optJ(b, t, c1, ths, s, cthr, nb, nx, T=TCL):
    """the option from its scalars, B = BJ (checkOptJ, CoverBound/HTermOptionJ.lean)"""
    H, k, a = TOTAL, FK, FA
    E = H + a * k
    o = OptJ()
    o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T = Fr(c1), [Fr(x) for x in ths], s, Fr(cthr), nb, list(nx), T
    m, n1, P = optJ_m(o), t.n1, t.P
    c1 = o.c1
    c1n, c1d = c1.numerator, c1.denominator
    def gEntry(n):
        if n ** k * c1d <= c1n * 2 ** E: return 0
        if n in o.nx:
            return cdiv(2 ** (D + 63) * lawSumN(k, a, n, T, lambda Y: max(0, Y * c1d - c1n * 2 ** E)), (2 ** a) ** (n * k) * (2 ** E * c1d))
        return min(cdiv(p1N(a, n) ** k * 2 ** (D + 63), 2 ** (H + 128 * k)),
                   cdiv(p2N(a, n) ** k * c1d * 2 ** (D + 63), 2 ** (2 * H + 128 * k) * 4 * c1n))
    def lawEN(n, th, cap):
        return cdiv(2 ** 128 * lawSumN(k, a, n, T, lambda Y: expAtN(th, cap, E, Y, s, P)), (2 ** a) ** (n * k) * 2 ** P)
    gk = tabJ(n1, gEntry)
    o.gt = [Fr(x, 2 ** (D + 63)) for x in gk]
    o.Jg = leafJ(n1, o.gt, Fr(1, 2 ** H))
    o.Eg = rup(tailSum(t, o.gt, o.Jg), D + 63 + 2 * b)
    o.at, o.Ja, o.Ea, o.ht, o.Jh, o.Eh = [], [], [], [], [], []
    for j in range(m + 1):
        th, cap = o.th[j], capQ(o, j)
        eA = expQN(th * c1, s, P)
        eH = expQN(th * cap, s, P)
        eH1 = cdiv(2 ** 128 * (eH - 2 ** P), 2 ** P)
        def aEntry(n):
            if n <= o.nb: return 0
            if n in o.nx: return lawEN(n, th, c1)
            return cdiv(2 ** 128 * eA, 2 ** P)
        def hEntry(n):
            if j < m and o.nb < n: return eH1
            if n in o.nx: return max(0, lawEN(n, th, cap) - 2 ** 128)
            # the quadratic bound with the cap z = U(n) when it is below cap (y <= U(n) with n views): zQ, A2Jn
            z = c2Q(n) if 1 <= n and c2Q(n) < cap else cap
            A2n = rup((Fr(expQN(th * z, s, P), 2 ** P) - 1 - th * z) / z ** 2, 2 * 127 + 64)
            return min(eH1, cdiv((th.numerator * A2n.denominator * p1N(a, n) ** k * 2 ** H +
                                  A2n.numerator * th.denominator * p2N(a, n) ** k) * 2 ** 128,
                                 th.denominator * A2n.denominator * 2 ** (2 * H + 128 * k)))
        at = [Fr(x, 2 ** 128) for x in tabJ(n1, aEntry)]
        Ja = leafJ(n1, at, Fr(eA, 2 ** P))
        ht = [Fr(x, 2 ** 128) for x in tabJ(n1, hEntry)]
        Jh = leafJ(n1, ht, Fr(eH, 2 ** P) - 1)
        o.at.append(at); o.Ja.append(Ja); o.Ea.append(rup(tailSum(t, at, Ja), 64 + 2 * b))
        o.ht.append(ht); o.Jh.append(Jh); o.Eh.append(rup(tailSum(t, ht, Jh), 64 + 2 * b))
    o.B = rup(optBJ(b, t, o), D + 63)
    return o

def optBJ(b, t, o):
    """2^b Eg + sum_j C(2^b, j) Ea_j^j sqUp(1 + Eh_j) / (expLow(th_j cthr) e th_j)"""
    tot = 2 ** b * o.Eg
    for j in range(optJ_m(o) + 1):
        th = o.th[j]
        tot += Fr(descF(2 ** b, j) // math.factorial(j)) * o.Ea[j] ** j * sqUp(t.P, b, 1 + o.Eh[j]) / \
            (expLow(th * o.cthr, t.J, t.P) * ELOW * th)
    return tot

def okJ(b, t, o):
    H, k, a = TOTAL, FK, FA
    c1 = o.c1
    m = optJ_m(o)
    return (0 < c1 and len(o.th) >= 1 and all(0 < th and th * c1 < 2 ** o.s for th in o.th) and 0 <= o.cthr and
            1 <= o.nb and o.nb ** k * c1.denominator <= c1.numerator * 2 ** (H + a * k) and o.T <= k and
            all(2 <= n for n in o.nx) and 1 <= t.n1 <= NMAX and 0 <= o.gt[0] and
            all(0 <= o.at[j][0] and 0 <= o.ht[j][0] for j in range(m + 1)) and 0 <= o.Eg and
            all(0 <= o.Ea[j] and 0 <= o.Eh[j] for j in range(m + 1)))

def checkOptJ(b, t, o):
    again = fill_optJ(b, t, o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T)
    return okJ(b, t, again) and optBJ(b, t, again) <= o.B

def Uq(n): return Fr(min(n, 2 ** FA) ** FK, 2 ** (TOTAL + FA * FK))

def class_law_f(k, a, n, T):
    """the class law in floats: [(y 2^H A^k / ..., P)] as (Y, P) with y = Y / 2^(H + a k)"""
    sts, (over, Yo) = lawZ(k, a, n, T)
    den = (2 ** a) ** (n * k)
    return [(Y, float(Fr(wt, den))) for wt, Y in sts] + [(Yo, float(Fr(over, den)))]

def conv_fast(v):
    """`convexify` on a float array v, bit for bit: the recurrence runs only from a point where the convex hull
    leaves v (found vectorized) until it rejoins v at two consecutive points"""
    import numpy as np
    v = np.asarray(v, dtype=float)
    n = len(v)
    if n < 2: return v
    viol = np.zeros(n, dtype=bool)
    viol[1] = v[0] > v[1]
    if n > 2: viol[2:] = 2 * v[1:-1] - v[:-2] > v[2:]
    idx = np.flatnonzero(viol)
    if len(idx) == 0: return v
    vl = v.tolist()
    h = list(vl)
    i = int(idx[0])
    while True:
        x = h[0] if i == 1 else 2 * h[i - 1] - h[i - 2]
        if x > vl[i]: h[i] = x
        i += 1
        if i >= n: break
        if h[i - 1] is vl[i - 1] and h[i - 2] is vl[i - 2]:      # back on v: the next point leaving it
            k = int(np.searchsorted(idx, i))
            if k == len(idx): break
            i = int(idx[k])
    return np.array(h)

def fsum_like(terms):
    """the builtin sum (from the int 0) of a sequence of float arrays, elementwise and bit for bit"""
    import numpy as np
    it = iter(terms)
    f = 0.0 + next(it)
    c = np.zeros_like(f)
    for x in it:
        t = f + x
        c = c + np.where(np.abs(f) >= np.abs(x), (f - t) + x, (x - t) + f)
        f = t
    return np.where((c != 0) & np.isfinite(c), f + c, f)

class JModel:
    """float model of BJ in units 2^-(D - 1)"""
    def __init__(self, t, nb, nx):
        import numpy as np
        self.np = np
        H, k, a = TOTAL, FK, FA
        self.t, self.nb, self.nx = t, nb, [n for n in nx if n <= t.n1]
        mu = float(t.mu)
        ps = [fexp(-mu + n * flog(mu) - flgamma(n + 1)) for n in range(t.n1 + 1)]
        # the float model stops where the Poisson weights vanish (the tables are convexified from the left)
        n1 = max([n for n in range(t.n1 + 1) if ps[n] > 1e-60 * max(ps)] + [min(t.n1, nb + NX_LEN + 1)])
        self.ps = np.array(ps[:n1 + 1])
        sc = two(D - 1)
        self.m1 = np.array([sc * two(-H) * fpowi(float(P1[n]), k) for n in range(n1 + 1)])
        self.m2 = np.array([two(2 * (D - 1 - H)) * fpowi(float(P2[n]), k) for n in range(n1 + 1)])
        self.U = np.array([sc * float(Uq(n)) for n in range(n1 + 1)])
        scY = sc * two(-(H + a * k))
        self.laws = {}
        for n in self.nx:
            law = class_law_f(k, a, n, TCL)
            self.laws[n] = (np.array([scY * float(Y) for Y, _ in law]), np.array([p for _, p in law]))
        self.ns = np.arange(n1 + 1)
    def pmean(self, v):
        return float(self.np.sum(self.ps * conv_fast(v)))
    def B(self, L, c, c1, ths):
        np = self.np
        nb = self.nb
        c2 = self.U[nb]; m = len(ths) - 1
        if c1 < c2: return 1e300
        g = np.where(self.U <= c1, 0.0, np.minimum(self.m1, self.m2 / (4 * c1)))
        for n, (y, p) in self.laws.items():
            if self.U[n] > c1: g[n] = np.sum(p * np.maximum(y - c1, 0))
        tot = L * self.pmean(g)
        for j, th in enumerate(ths):
            cap = c1 if j == m else c2
            if th * c1 > 600: return 1e300
            eA, eH = fexp(th * c1), fexp(th * cap)
            capn = np.minimum(self.U, cap); capn = np.where(capn > 0, capn, cap)
            A2 = (fexp_np(th * capn) - 1 - th * capn) / (capn * capn)
            h = np.minimum(eH - 1, th * self.m1 + A2 * self.m2)
            if j < m: h = np.where(self.ns > nb, eH - 1, h)
            av = np.where(self.ns > nb, eA, 0.0)
            for n, (y, p) in self.laws.items():
                if not (j < m and n > nb): h[n] = np.sum(p * fexp_np(th * np.minimum(y, cap))) - 1
                if n > nb: av[n] = np.sum(p * fexp_np(th * np.minimum(y, c1)))
            Eh = self.pmean(h)
            Ea = self.pmean(av) if j > 0 else 1.0
            if Ea <= 0: return 1e300
            lt = flgamma(L + 1) - flgamma(j + 1) - flgamma(L - j + 1) + j * flog(Ea) + \
                L * flog1p(Eh) - th * c - 1 - flog(th)
            tot += fexp(min(lt, 700))
        return tot
    def best(self, L, c, seeds=()):
        """Nelder-Mead over (log c1, log th_0, ..., log th_m) from a few starts: three relative to the threshold c
        and the seeds (c1, th), absolute (one Chernoff factor: every th_j = th)"""
        np = self.np
        c2 = float(self.U[self.nb])
        def f(z):
            c1 = fexp(z[0]); ths = [fexp(x) for x in z[1:]]
            if c1 <= c2 * (1 + 1e-6): return 1e300
            return float(self.B(L, c, c1, ths))
        best = None
        starts = [flog_np(np.array(s0[:M_TERMS + 2]) * np.array([c / 2] + [2 / c] * (M_TERMS + 1)))
                  for s0 in ([1.77, 8.0, 2.6, 0.5], [1.6, 8.0, 3.0, 0.6], [1.9, 8.0, 2.3, 0.45])]
        starts += [flog_np(np.array([c1] + [th] * (M_TERMS + 1))) for c1, th in seeds]
        for x0 in starts:
            x0 = x0.tolist()
            x0[0] = max(x0[0], flog(c2 * 1.01 + 1e-300))
            r = nelder_mead(f, x0)
            if best is None or r[0] < best[0]: best = r
        val, z = best
        return val, fexp(z[0]), [fexp(x) for x in z[1:]]

def nb_of(c):
    """the largest count of views n with U(n) <= c (absolute units)"""
    n = 1
    while n + 1 <= 150 and Uq(n + 1) <= c: n += 1
    return n

_JM = {}

def make_optJ(b, t, cthr, seeds=()):
    """the best option of the split by big indices at the threshold cthr, None if none is found; seeds: float
    parameters (c1, th) of one Chernoff factor in units 2^-(D - 1), 2^(D - 1) (FModel.best)"""
    L = 2 ** b
    c = float(cthr * 2 ** (D - 1))
    best = None
    nb0 = nb_of(cthr)
    for nb in (nb0 - 1, nb0):
        if nb < 1 or Uq(nb) == 0: continue
        key = (id(t), nb)
        if key not in _JM:
            _JM[key] = JModel(t, nb, range(max(2, nb), nb + NX_LEN))
        jm = _JM[key]
        val, c1s, ths = jm.best(L, c, seeds)
        if not val < 1e299: continue
        c1 = dyadic(c1s, 24) * Fr(1, 2 ** (D - 1))
        while Uq(nb) > c1: c1 += Fr(1, 2 ** (D - 1)) * Fr(2) ** (ilog2(c1s) - 24)
        thq = [dyadic(x, 24) * 2 ** (D - 1) for x in ths]
        s = max(0, clog2(float(max(thq) * c1) + 1e-300) + 12)
        o = fill_optJ(b, t, c1, thq, s, cthr, nb, jm.nx)
        if okJ(b, t, o) and (best is None or o.B < best.B): best = o
    return best

def make_opt(b, t, fm, cthr):
    """the option of the smaller bound at the exact threshold cthr: one Chernoff factor (OptF) or the split by
    big indices (OptJ)"""
    o, H = make_optF(b, t, fm, cthr)
    oj = make_optJ(b, t, cthr, seeds=[o.seed])
    if oj is not None and oj.B < o.B:
        return oj, H
    return o, H

def checkOpt(b, t, o):
    return checkOptJ(b, t, o) if o.kind == 'J' else checkOptF(b, t, o)


# ---------------- the large route (LargeBudget/Covers.lean) ----------------

def entry_ok(b, N, o, qa, qb):
    if not (2 * qb <= 2 ** D): return False
    if not (o.cthr <= betaWQ(qb)): return False
    lhs = qb * o.B + Fr(qb + CUSHION + N, 2 ** slackOf(D))
    rhs = Fr(qa, 2 ** D) ** 2 + Fr(CUSHION, 2 ** (D - 1))
    return lhs <= rhs

GRID = 64
# Near the top of the large route (x > 2^FINE_FROM) the threshold of an entry is taken on the finer grid 1/FINE in
# log2 x: the coarse grid's rounding stalls the chain of the key that keeps every instance below the top. The
# checker asks only cthr <= betaWQ(qb) of every entry.
FINE, FINE_FROM = 4096, -1.25

class Builder:
    def __init__(self, b, N, t, fm):
        self.b, self.N, self.t, self.fm = b, N, t, fm
        self.opts = {}
    def opt_for(self, key):
        if key not in self.opts:
            xg = fpow2(key / FINE)
            # the threshold betaWQ(qb) >= 2^-(D - 1) (1 - qb/2^D) > 2^-(D - 1) (1 - xg) for every qb <= xg 2^D
            cthr = dyadic_down((1 - xg) * (1 - 1e-9), 40) * Fr(1, 2 ** (D - 1))
            o, _ = make_opt(self.b, self.t, self.fm, cthr)
            self.opts[key] = o
        return self.opts[key]
    def key_of(self, qb):
        l = flog2(qb / two(D))
        if l > FINE_FROM: return math.ceil(l * FINE)
        return math.ceil(l * GRID) * (FINE // GRID)
    def ok(self, qa, qb):
        if 2 * qb > 2 ** D: return None
        k = self.key_of(qb)
        return k if entry_ok(self.b, self.N, self.opt_for(k), qa, qb) else None
    def build(self, qstart, TOP, maxint=4000):
        qa = qstart
        out = []
        while True:
            if len(out) >= maxint: return None
            if self.ok(qa, qa) is None: return None
            k = self.ok(qa, TOP)
            if k is not None:
                out.append((qa, TOP, k))
                return out
            def qb_of(i): return min(TOP, int(qa * fpow2(i / 256.0)))
            lo, i = 0, 1
            while qb_of(i) < TOP and self.ok(qa, qb_of(i)) is not None:
                lo = i
                i *= 2
            hi = i
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if self.ok(qa, qb_of(mid)) is not None: lo = mid
                else: hi = mid
            qb = qb_of(lo)
            if lo == 0:
                a, z = qa, qb_of(1)
                while z - a > 1:
                    mm = (a + z) // 2
                    if self.ok(qa, mm) is not None: a = mm
                    else: z = mm
                qb = a
            k = self.ok(qa, qb)
            if k is None: return None
            out.append((qa, qb, k))
            qa = qb + 1

def chainF(b, N, qtop, opts, last, entries):
    for (qa, qb, j) in entries:
        if not (qa <= last): return False
        if not (j < len(opts) and entry_ok(b, N, opts[j], qa, qb)): return False
        last = qb + 1
    return qtop < last


def cover_segment(b, N, qtop, hv, qstart):
    """the cover of the budgets [qstart, qtop] (heavy: one heavy message), None if it fails"""
    tc = make_poisT(b, N, qtop, heavy=hv)
    assert checkPT(tc) and (checkRateH(b, N, qtop, tc) if hv else checkRate(b, N, qtop, tc))
    B = Builder(b, N, tc, FModel(tc))
    raw = B.build(qstart, qtop)
    if raw is None:
        return None
    keys = sorted(set(k for (_, _, k) in raw))
    idx = {k: i for i, k in enumerate(keys)}
    opts = [B.opts[k] for k in keys]
    entries = [(qa, qb, idx[k]) for (qa, qb, k) in raw]
    assert all(checkOpt(b, tc, oo) for oo in opts)
    assert chainF(b, N, qtop, opts, qstart, entries)
    return dict(qtop=qtop, qstart=qstart, t=tc, opts=opts, entries=entries)

# ---------------- Lean output ----------------

def q(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)

OPT_FIELDS = ('c1', 'th', 'cthr', 's', 'eC', 'A2', 'gt', 'Jg', 'ht', 'Jh', 'Eg', 'Ee', 'B')

def lean_opt(b, tab, t, o):
    if o.kind == 'J':
        again = fill_optJ(b, t, o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T)
        assert okJ(b, t, again) and again.B == o.B, 'the scalars do not give the bound'
        return '.J ⟨%s,\n    [%s],\n    %s, %d, %d, [%s], %d,\n    %s⟩' % (
            q(o.c1), ', '.join(q(x) for x in o.th), q(o.cthr), o.s, o.nb, ', '.join(str(n) for n in o.nx), o.T, q(o.B))
    again = fill_opt(b, t, o.c1, o.th, o.s, o.cthr)
    assert all(getattr(again, f) == getattr(o, f) for f in OPT_FIELDS), 'the scalars do not rebuild the option'
    return '.F (buildOptD %d %d %d %d %d %s\n    (%s) %s %d\n    (%s))' % (D, TOTAL, b, FK, FA, tab, q(o.c1), q(o.th), o.s, q(o.cthr))

def lean_tab(t):
    again = fill_poisT(t.m, t.P, t.J, t.n1)
    assert (again.m, again.P, again.J, again.pm) == (t.m, t.P, t.J, t.pm), 'the scalars do not rebuild the table'
    return 'poisOf %d %d %d %d\n    %d' % (t.m, t.P, t.J, t.n1, t.pm[0])

def cover_def(name, qtop, tab, opts, entries):
    ents = ',\n    '.join('(%d, %d, %d)' % e for e in entries)
    return 'def %s : CoverW where\n  qtop := %d\n  tab := %s\n  opts := [%s]\n  entries := [\n    %s]\n' % (
        name, qtop, tab, ', '.join(opts), ents)

def emit_heavy_cover(b, N, qstart, out_dir, mod_prefix, tag):
    """Build and emit HeavyCoverData.lean and HeavyCover.lean covering [qstart, 2^(D-1)] with one heavy cover."""
    cv = cover_segment(b, N, 1 << (D - 1), True, qstart)
    assert cv is not None, f"heavy cover failed for b={b} N={N} qstart={qstart}"
    os.makedirs(out_dir, exist_ok=True)
    data = [
        'module', '',
        'public import Proof.Certificates.BuildLevels', '',
        '@[expose] public section', '',
        'namespace leanSphincs.Security.H0', '',
        'set_option maxRecDepth 1000000',
        'set_option maxHeartbeats 0',
        'set_option Elab.async false', '',
        '/-- Poisson table of heavy cover 0 (budgets up to %d). -/' % cv['qtop'],
        'def tabch_%s_0 : PoisT := %s' % (tag, lean_tab(cv['t'])), '',
    ]
    onames = []
    for oi, o in enumerate(cv['opts']):
        name = 'largeh_%s_0_%d' % (tag, oi)
        onames.append(name)
        data.append('def %s : Opt := %s' % (name, lean_opt(b, 'tabch_%s_0' % tag, cv['t'], o)))
        data.append('def %s_cB : ℚ × ℚ :=\n    (%s,\n     %s)' % (name, q(o.cthr), q(o.B)))
        data.append('')
    data.append('/-- Heavy cover 0: every budget from %d to %d. -/' % (cv['qstart'], cv['qtop']))
    data.append(cover_def('coverh_%s_0' % tag, cv['qtop'], 'tabch_%s_0' % tag, onames, cv['entries']).rstrip('\n'))
    data.append('')
    data.append('end leanSphincs.Security.H0')

    data_path = os.path.join(out_dir, 'HeavyCoverData.lean')
    with open(data_path, 'w') as f:
        f.write('\n'.join(data) + '\n')

    check = [
        'module', '',
        f'public import {mod_prefix}.HeavyCoverData', '',
        '@[expose] public section', '',
        'namespace leanSphincs.Security.H0', '',
        'set_option maxRecDepth 1000000',
        'set_option maxHeartbeats 0',
        'set_option Elab.async false', '',
        f'theorem tabch_{tag}_0_ok : checkPT tabch_{tag}_0 = true := checkPT_poisOf (by decide +kernel)', '',
    ]
    for name in onames:
        check.append(
            f'theorem {name}_ok : checkOptBD {D} {TOTAL} {b} {FK} {FA} tabch_{tag}_0 {name} {name}_cB = true :=\n'
            f'    by decide +kernel'
        )
        check.append('')
    cb_list = ', '.join(f'{n}_cB' for n in onames)
    ok_chain = ' <| '.join([f'.cons {n}_ok' for n in onames] + ['.nil'])
    check.extend([
        f'theorem coverh_{tag}_0_ok : checkCoverHD {D} {TOTAL} {b} {FK} {FA} {CUSHION} {N} {qstart} coverh_{tag}_0 = true :=',
        f'  checkCoverHD_of_pt [{cb_list}]',
        f'    ({ok_chain})',
        f'    tabch_{tag}_0_ok',
        f'    (by decide +kernel)', '',
        f'/-- The heavy cover reaches every budget below `2^{D - 1}` starting at `{qstart}`. -/',
        f'theorem covers_{tag}_ok : ForsPotential.checkCoversHD {D} {TOTAL} {b} {FK} {FA} {CUSHION} {N} {qstart} [] [coverh_{tag}_0] = true := by',
        '  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]',
        f'  exact ⟨coverh_{tag}_0_ok, by decide +kernel⟩', '',
        'end leanSphincs.Security.H0',
    ])
    check_path = os.path.join(out_dir, 'HeavyCover.lean')
    with open(check_path, 'w') as f:
        f.write('\n'.join(check) + '\n')
    return [data_path, check_path]
