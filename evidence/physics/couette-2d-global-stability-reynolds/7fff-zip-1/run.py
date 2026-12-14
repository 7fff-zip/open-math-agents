# Modified by 7fff-zip from CharlyCst https://github.com/lefttosolve2/open-math-agents/pull/287355 (Apache-2.0). Raise the verified Reynolds number by 1/8192.
"""Certified full-spectrum global stability bound for 2D plane Couette flow at L = 1659/1000.

Proves 0 <= kappa(1659/1000) <= 8192/4194305 (i.e. Re_G(1659/1000) >= 4194305/8192) using:
  1. An outer absorbing chain of 12 quadratic Lyapunov stages with exact cubic
     Bernstein moment-cover checks and on-the-fly Woodbury lower-bound certification at r = 4194305/8192
     and r = 0 (proving all r in [0, 4194305/8192] by exact affinity in Re).
  2. A multi-mode + odd k=0 mean-flow inner decay basin (7 modes,
     12 occupation cells, 585 exact polynomial
     zero-sum identities) verified at both r = 4194305/8192 and r = 0 with full horizontal and vertical
     infinite-dimensional tail deductions.
  3. An exact infinite-dimensional S-lemma containment proof bridging the final outer absorbing
     ellipsoid into the inner decay basin.

Attribution:
  The Fourier--Legendre trial-space discretization, infinite-dimensional tail-reduction bounds,
  and residual-verified Cholesky outward ball arithmetic follow jaykobdetar's Apache-2.0 checker
  (GitHub commit 8e9fbddb3ca4b096f2fc4450deed8573bf20eb8d) and moussan's exact-integer cubic
  Bernstein moment-cover check (PR #271386).
"""
import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import base64
import json
import lzma
import sys
import time
import itertools
from fractions import Fraction as F
from math import isqrt
import numpy as np


def check(ok, msg="certificate mismatch"):
    if not ok:
        raise ArithmeticError(msg)


def mag(x):
    return np.abs(x.real) + np.abs(x.imag) if np.iscomplexobj(x) else np.abs(x)


EPS = 2.0**-47
PAD = 1.0e-220
SCALE = 2**35
ID_SCALE = 2**30
Y_SCALE = 2**28
PHASE = 15000


class B:
    """Complex disks in the l1 norm on real and imaginary parts."""

    __array_priority__ = 10000

    def __init__(self, c, r=0.0):
        self.c = np.asarray(c, dtype=complex if np.iscomplexobj(c) else float)
        self.r = np.broadcast_to(np.asarray(r, dtype=float), self.c.shape)

    def __getitem__(self, key):
        return B(self.c[key], self.r[key])

    def __neg__(self):
        return B(-self.c, self.r)

    @property
    def H(self):
        return B(self.c.conj().T, self.r.T)

    @property
    def conj(self):
        return B(self.c.conj(), self.r)

    @property
    def re(self):
        return B(self.c.real, self.r)

    @property
    def im(self):
        return B(self.c.imag, self.r)

    def __add__(self, Y):
        y = ball(Y)
        c = self.c + y.c
        r = (self.r + y.r + EPS * mag(c)) * (1 + EPS) + PAD
        return B(c, r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-ball(y))

    def __rsub__(self, y):
        return ball(y) + (-self)

    def __mul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        r = (a * (y.r + EPS * b) + self.r * (b + y.r)) * (1 + 4 * EPS) + PAD
        return B(self.c * y.c, r)

    __rmul__ = __mul__

    def __matmul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        q = EPS * (self.c.shape[-1] + 1)
        r = (a @ (y.r + q * b) + self.r @ (b + y.r)) * (1 + 4 * q) + PAD
        return B(self.c @ y.c, r)

    def reciprocal(self):
        x = self.c
        check(x.ndim == 0 and not np.iscomplexobj(x) and x > self.r, "reciprocal not positive")
        d = 1.0 / x
        return B(d, (d * self.r / (x - self.r) + EPS * d) * (1 + 4 * EPS) + PAD)

    def upper(self):
        return float(np.nextafter(self.c + self.r, np.inf))

    def lower(self):
        return float(np.nextafter(self.c - self.r, -np.inf))

    def sym(self):
        return (self + self.H) * 0.5


def ball(x):
    return x if isinstance(x, B) else B(x)


def vec(x, scale_exp=35):
    a = np.asarray(x, dtype=object)
    check(all(isinstance(int(v), int) and abs(int(v)) < 2**53 for v in a.flat), "vec int range")
    return B(np.asarray(x, dtype=float) * (2.0**-scale_exp))


def scalar(x, scale_exp=35):
    return vec([x], scale_exp=scale_exp)[0]


def rational(x):
    u = float(x)
    return B(u, abs(u) * EPS + PAD)


def exactroot(x):
    q = 1 << 52
    a = isqrt(x.numerator * q * q // x.denominator)
    check(0 <= a < 2**53)
    return B(a / q, 2.0**-52)


def atan_rat(q):
    return sum(F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(19))


def wave():
    w = (16 * atan_rat(5) - 4 * atan_rat(239)) * F(2000, 1659)
    return B(float(w), 2.0**-48)


def outer(a, b):
    a = ball(a)
    b = ball(b)
    return a[:, None] * b[None, :]


def zero(n):
    return B(np.zeros((n, n)))


def blank(n):
    t = zero(n)
    t.r = t.r.copy()
    return t


def hcat(a, b):
    return B(np.hstack((a.c, b.c)), np.hstack((a.r, b.r)))


def patch(A, rows, cols, T):
    key = np.ix_(rows, cols)
    v = A[key] + T
    A.c[key] = v.c
    A.r[key] = v.r


def sparse(dim, indices, value):
    ve = np.zeros(dim)
    ve[indices] = value.c
    check(np.all(value.r == 0))
    return B(ve)


def scatter(t, a, i):
    x = B(np.zeros(a))
    x.r = x.r.copy()
    x.c[i] = t.c
    x.r[i] = t.r
    return x


def asrat(matrix):
    c = np.array(matrix, dtype=float)
    return B(c, EPS * np.abs(c) + PAD)


def gaunt(d, n):
    out = np.zeros((n * n, d))
    for i in range(n):
        v = [F(int(i == j), 2 * i + 1) for j in range(n + d)]
        last = [F(0)] * len(v)
        for k in range(d):
            out[i * n : i * n + n, k] = list(map(float, v[:n]))
            if k == d - 1:
                break
            t = []
            for j in range(len(v) - 1):
                z = ((j + 1) * v[j + 1] + j * v[j - 1]) / (2 * j + 1)
                t.append(((2 * k + 1) * z - k * last[j]) / (k + 1))
            last, v = v, t
    return B(out, EPS * np.abs(out) + PAD)


def bernstein_poly(d):
    M = []

    def raise1(row, a=F(1), b=F(1)):
        n = len(row)
        return [
            ((n - k) * a * x + k * b * y) / n
            for k, (x, y) in enumerate(zip(row + [F(0)], [F(0)] + row))
        ]

    for i in range(32):
        a = F(i - 16, 16)
        b = a + F(1, 16)
        p = [[F(1)], [a, b]]
        for k in range(1, d - 1):
            t = raise1(p[-1], a, b)
            u = raise1(raise1(p[-2]))
            p.append([((2 * k + 1) * x - k * y) / (k + 1) for x, y in zip(t, u)])
        for r in range(d):
            while len(p[r]) < d:
                p[r] = raise1(p[r])
        M.extend(zip(*p))
    return asrat(M)


class Forms:
    """Exact-polynomial Fourier--Legendre operators with outward ball bounds."""

    def __init__(self, N=41, K=8, d=17):
        self.N = N
        self.K = K
        self.d = d
        self.tail_shift = d + 2  # exact max vertical index shift for deg(f)<=d-2, deg(g)<=d-1, deg(Wp)<=d-1
        self.alpha = wave()
        self.n = N + 3
        self.dim = N + 2 * K * (N - 1)
        n = self.n
        J = np.arange(n)
        u = np.sqrt(2 * J + 1.0)
        self.root = B(u, u * EPS)
        P = np.zeros((n, n))
        for i in range(1, n - 1):
            x = F(1, 2 * (2 * i + 1))
            P[i + 1, i] = float(x)
            P[i - 1, i] = -float(x)
        self.P = B(P, np.abs(P) * EPS + PAD)
        self.inj = B(np.eye(n)) * self.root[None, :]
        self.I = self.P @ self.inj
        self.II = self.P @ self.I
        self.gaunt = gaunt(d, n)
        self.bern = bernstein_poly(d)
        self.measure = B(1 / (2 * J + 1.0), EPS / (2 * J + 1.0))
        self.mass = B(np.diag(self.measure.c), np.diag(self.measure.r))
        self.coord = self.mult(B(np.eye(d)[:, 1] * 0.5))

        self.ids = {0: np.arange(N)}
        self.fields = {0: (self.I[:, 1 : N + 1], B(np.zeros((n, N))))}
        self.l = [B(np.zeros((N, N)))]
        self.g = [self.gram(self.fields[0][0])]
        self.diff = [B(np.eye(N))]
        self.proj = [B(np.eye(N))]
        self.zeta = B(np.array([1j**i for i in range(N - 1)])) * exactroot(F(1, 2))
        for k in range(1, K + 1):
            a = self.alpha * k
            ids = N + np.arange((2 * k - 2) * (N - 1), 2 * k * (N - 1))
            self.ids[k] = self.ids[-k] = ids
            X = self.extend(self.I)
            Y = self.extend(self.II) * (-1j) * a
            self.fields[k] = (X, Y)
            self.fields[-k] = (X.conj, Y.conj)
            xg = self.gram(X) * 2
            yg = self.gram(Y) * 2
            self.g.append(xg + yg)
            L = (X.H @ (self.coord @ X) + Y.H @ (self.coord @ Y)) * (1j) * a + X.H @ (
                self.mass @ Y
            )
            self.l.append(2 * L.re)
            E = B(np.eye(len(ids)))
            self.diff.append(E + a * a * (2 * xg + yg))
            self.proj.append(
                E + a * a * (4 * self.gram(X, N) + 2 * self.gram(Y, N - 1))
            )

    def extend(self, H):
        u = H[:, 2 : self.N + 1] * self.zeta[None, :]
        return hcat(u, 1j * u)

    def mult(self, c):
        a = self.gaunt @ c[: self.d]
        return B(a.c.reshape(self.n, self.n), a.r.reshape(self.n, self.n))

    def gram(self, X, j=None):
        Y = X[:j, :]
        return (Y.H @ (Y * self.measure[:j, None])).re

    def coeffs(self, k, c):
        t = c * self.zeta[: len(c.c)]
        a = self.alpha * k
        ids = np.arange(2, 2 + len(c.c))
        H = self.inj[:, ids] @ t
        X = self.I[:, ids] @ t
        Y = self.II[:, ids] @ t
        return 1j * a * X, 0.5 * (H + a * a * Y)

    def mono(self, x):
        check(np.max(mag(x.c[self.d :]), initial=0.0) == 0.0, "polynomial degree exceeds H.d")
        return self.bern @ x[: self.d]

    def sup(self, x):
        y = self.mono(x)
        return B(
            float(np.max(np.sqrt(y.c.real**2 + y.c.imag**2) + y.r)) * (1 + 1.0e-10)
            + 1.0e-12
        )

    def stress(self, k, c):
        """Two real Reynolds-stress forms for harmonic k >= 1 and Bernstein supremum."""
        f, g = self.coeffs(k, c)
        bound = max(self.sup(f + 1j * g).c, self.sup(f - 1j * g).c)
        u = self.mult(f)
        v = self.mult(g)
        Re = blank(self.dim + 1)
        Im = blank(self.dim + 1)
        for i in range(-self.K, self.K - k + 1):
            j = i + k
            x, y = self.fields[i]
            X, Y = self.fields[j]
            h = X.H @ (u @ x + v @ y) + Y.H @ (v @ x - u @ y)
            patch(Re, self.ids[j], self.ids[i], 2 * h.re)
            patch(Im, self.ids[j], self.ids[i], -2 * h.im)
        return Re.sym(), Im.sym(), B(bound)

    def stress_k0(self, v0_full):
        """Exact k=0 Reynolds-stress matrix S_0 satisfying u^T S_0 u = -<(u.grad)u, v_0> = <u_1, v_0' u_2>
        and Bernstein supremum bound 0.5 * sup |v_0'(y)| (so |u^T S_0 u| <= bound * ||u||^2)."""
        Vp = self.inj[:, 1 : self.N + 1] @ v0_full
        bound = self.sup(Vp) * 0.5
        T = self.mult(Vp)
        S0 = blank(self.dim)
        for k in range(1, self.K + 1):
            X, Y = self.fields[k]
            blk = (2 * (X.H @ (T @ Y)).re).sym()
            patch(S0, self.ids[k], self.ids[k], blk)
        return S0.sym(), bound


def loss(H, j):
    return (
        1 + (H.alpha * H.alpha) * (H.K**2) * rational(F(1, (2 * j - 3) * (2 * j + 1)))
    ) * rational(F(1, (2 * j - 1) * (2 * j + 3)))


def pd_factor_rowsum(X, r_rowsum, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    """Residual-verified Cholesky certification using symmetric ball radius row-sums r_rowsum.
    Exact Gershgorin identity: for symmetric r >= 0, sum_j max(r_ij + |res_ij|, r_ji + |res_ji|)
    == r_rowsum[i] + sum_j max(|res_ij|, |res_ji|).
    """
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    for margin in margins:
        try:
            L = np.linalg.cholesky(X - margin * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        res = X - L @ L.T
        res.flat[:: n + 1] -= margin
        ares = np.abs(res)
        err = float(np.max(r_rowsum + np.sum(np.maximum(ares, ares.T), axis=1)))
        err += (4 * EPS * n) * float(np.sum(L**2)) + EPS * float(np.max(np.sum(np.abs(X), axis=1)))
        err_u = err * 1.000001 + 1.0e-100
        if err_u < margin:
            return L, float(np.nextafter(margin - err_u, -np.inf))
    raise ArithmeticError("pd certification failed")


def pd_factor(A, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    """Residual-verified Cholesky certification of strict positive definiteness of ball matrix A.
    Returns (L, gamma) proving v^T A_true v >= ||L^T v||^2 + gamma * ||v||^2 for all A_true in A.
    """
    X = A.c
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    r_sym = np.maximum(A.r, A.r.T)
    return pd_factor_rowsum(X, np.sum(r_sym, axis=1), margins=margins)


def pd(A):
    _, gamma = pd_factor(A)
    return gamma


def component(H, p, im):
    n = H.N
    if p == 0:
        return H.ids[0]
    return H.ids[p][(n - 1) * im : (n - 1) * (im + 1)]


class Stage:
    """Outer absorbing stage at Reynolds number R (with r=0 form E and r=R pencil A)."""

    def __init__(self, H, R_val, prev, row):
        self.H = H
        self.R = R_val
        d = H.dim
        N = H.N
        b, s, w, u, v, j, l, Fij = row
        max_w = (H.d - 1) // 2  # 7 for d=15, 8 for d=17
        max_uv = H.d - 4        # 11 for d=15, 13 for d=17
        check(len(w) <= max_w and len(u) <= max_uv and len(v) <= max_uv and N >= 20, "Stage deg")
        check(b > 2**14 and s > 0, "Stage b,s")
        self.b = b = scalar(b)
        self.s = s = scalar(s)
        self.delta = B(0.0)
        self.w = w = sparse(N, np.arange(1, 2 * len(w), 2), vec(w))
        self.m = {1: scalar(j), 2: scalar(l)}
        self.v = {}
        self.norm = {}
        self.Wp = H.inj[:, 1 : N + 1] @ w
        self.bound = {0: H.sup(B(np.eye(H.n)[:, 0]) - self.Wp), 1: B(0.0), 2: B(0.0)}
        T = H.mult(self.Wp)
        z = B(np.eye(d + 1)[d])
        ell = {5: z}
        self.A = {k: blank(d + 1) for k in (1, 3, 4, 5)}
        self.E = blank(d + 1)
        self.S = blank(d + 1)
        for k, ix in H.ids.items():
            if k < 0:
                continue
            G = H.g[k]
            D = H.proj[k]
            L = H.l[k]
            A = D - (s * 0.5) * G
            C = L.sym()
            if k:
                X, Y = H.fields[k]
                C = C - (2 * (X.H @ (T @ Y)).re).sym()
            P = G
            if k in (1, 2):
                i = 2 * k - 1
                co = vec(u if k == 1 else v)
                m = self.m[k]
                active = bool(np.any(co.c))
                check((active and prev is not None and m.c > 0) or (not active and m.c == 0), "active/m")
                if active:
                    rt, it, self.bound[k] = H.stress(k, co)
                    self.A[i] = rt * (R_val * m)
                    if k == 2:
                        self.A[i + 1] = it * (R_val * m)
                for ii in (0, 1):
                    a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                    self.v[i + ii] = a
                    h = G @ a
                    self.norm[i + ii] = a @ h
                    check(self.norm[i + ii].upper() < 1.0, "mode norm < 1")
                    if active:
                        ap = prev.v[i + ii]
                        cross = h @ ap
                        e = a @ h + cross * cross * (1 - prev.norm[i + ii]).reciprocal()
                        check((m * m - prev.b * prev.b * e).lower() > 0.0, "moment cap")
                        if i + ii != 2:
                            ell[i + ii] = scatter(h * m.reciprocal(), d + 1, ix)
                    A = A - outer(h, H.diff[k] @ a - s * 0.5 * h).sym()
                    C = C - outer(h, L.H @ a).sym()
                    if i + ii == 2:
                        A = A + PHASE * outer(h, h)
                    P = P - outer(h, h)
            patch(self.E, ix, ix, A)
            patch(self.A[5], ix, ix, A + R_val * C)
            patch(self.S, ix, ix, P * 0.5)
        gw = H.g[0] @ w
        ww = w @ gw
        hz = scatter(w - s * gw, d + 1, H.ids[0])
        goal = b - 2.0**-23
        shift = outer(z, hz).sym() + outer(z, z) * (s * 0.5 * (goal * goal - ww))
        self.E = self.E + shift
        self.A[5] = self.A[5] + shift
        self.S = (
            self.S
            + outer(z, scatter(gw, d + 1, H.ids[0])).sym()
            + outer(z, z) * (0.5 * (ww - b * b))
        )
        self.prev = prev.S if prev is not None else None
        self.ell = ell
        for ij, terms in Fij.items():
            i, j_idx = map(int, ij)
            check(i in ell and j_idx in ell, "Fij keys")
            arr = np.zeros(d + 1)
            for k_code, t_vals in terms:
                if k_code == 99:
                    check(len(t_vals) == 1)
                    arr[d] = scalar(t_vals[0], scale_exp=30).c
                else:
                    ix = component(H, abs(k_code), int(k_code < 0))
                    check(len(t_vals) <= len(ix))
                    arr[ix[: len(t_vals)]] = vec(t_vals, scale_exp=30).c
            f = B(arr)
            self.A[i] = self.A[i] + outer(f, ell[j_idx]).sym()
            self.A[j_idx] = self.A[j_idx] - outer(f, ell[i]).sym()


def reduce_form(Q, M, r, rho, c1, c2):
    """Exact horizontal and vertical tail deduction for an outer stage form."""
    H = Q.H
    n = H.N
    k = H.K
    c0 = (Q.s + rho + r * Q.bound[0]) * 0.5 + Q.delta
    c = c1 + c2
    check((H.alpha * H.alpha * (k + 1) ** 2 - c0 - 2 * c).lower() > 0, "horiz tail")
    a = M.sym()
    a.r = a.r.copy()
    for i, t in [(k, c), (k - 1, c2)]:
        patch(a, H.ids[i], H.ids[i], -t * H.g[i])
    C = c0 + 3 * c
    j = n + 1 - H.tail_shift
    tail = loss(H, n + 1)
    p = C * C * tail * loss(H, j) * (1 - C * tail).reciprocal()
    shell = np.where(
        np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k)] >= j
    )[0]
    minus = a[shell, shell] - p
    a.c[shell, shell] = minus.c
    a.r[shell, shell] = minus.r
    g = np.ones(H.dim + 1)
    g[-1] = 5.0
    return a * B(g[:, None] * g[None, :])


# Exact cubic Bernstein cover (exact integer arithmetic)
CORNERS = tuple(itertools.product((0, 1), repeat=3))
CUBIC_GRID = tuple(itertools.product(range(4), repeat=3))
TO_BERNSTEIN = np.array(
    [[6, 0, 0, 0], [-5, 18, -9, 2], [2, -9, 18, -5], [0, 0, 0, 6]], dtype=object
)
WEIGHTS = [
    [(i if a else 3 - i) * (j if b else 3 - j) * (k if c else 3 - k) for i, j, k in CUBIC_GRID]
    for a, b, c in CORNERS
]


def check_moment_cover(lower_bounds):
    """Prove positivity of t^T Y(t) t on {x^2+y^2+w^2 <= 1, x>=0, w>=0} in exact integer arithmetic."""
    def visit(lo, hi, depth):
        div = 2**depth
        if sum(max(0, l, -h) ** 2 for l, h in zip(lo, hi)) > div**2:
            return 1
        corners = [
            tuple(F(h if b else l, div) for b, l, h in zip(bits, lo, hi))
            for bits in CORNERS
        ]
        if all(v in lower_bounds for v in corners):
            sites = np.array(
                [[3 * l + i * (h - l) for l, h, i in zip(lo, hi, ijk)] + [3 * div] for ijk in CUBIC_GRID],
                dtype=object,
            )
            samples = np.zeros(64, dtype=object)
            for v, weights in zip(corners, WEIGHTS):
                values = np.sum((sites @ lower_bounds[v]) * sites, axis=1)
                samples += np.array(weights, dtype=object) * values
            check(all(type(v) is int for v in samples))
            coefficients = samples.reshape(4, 4, 4)
            for axis in range(3):
                coefficients = np.moveaxis(
                    np.tensordot(TO_BERNSTEIN, coefficients, axes=(1, axis)), 0, axis
                )
            if min(coefficients.flat) > 0:
                return 1
        check(depth < 17, "bernstein depth exceeded")
        mid = [l + h for l, h in zip(lo, hi)]
        return sum(
            visit(
                [m if b else 2 * l for b, m, l in zip(bits, mid, lo)],
                [2 * h if b else m for b, m, h in zip(bits, mid, hi)],
                depth + 1,
            )
            for bits in CORNERS
        )

    return visit([0, -1, 0], [1, 1, 1], 0)


def solve_lower_blocked(L, RHS, bs=64):
    """Blocked forward substitution L Z = RHS using small diagonal solves + BLAS gemm (pure NumPy)."""
    n = L.shape[0]
    Z = RHS.copy()
    for i in range(0, n, bs):
        i2 = min(n, i + bs)
        Z[i:i2] = np.linalg.solve(L[i:i2, i:i2], Z[i:i2])
        if i2 < n:
            Z[i2:] -= L[i2:, i:i2] @ Z[i:i2]
    return Z


def verify_stage_bern3d(stage, prev, nodes_data, mu=200.0):
    """Certify a 3D Bernstein stage from compact [(pt, rho_str), ...] using ONE residual-verified
    Cholesky per node via the exact 1-Cholesky Schur-complement Woodbury lemma!"""
    H = stage.H
    d = H.dim
    n = H.N
    k_max = H.K
    T4_rows = [stage.ell[1], stage.ell[3], stage.ell[4], stage.ell[5]]
    T4 = B(np.stack([v.c for v in T4_rows]), np.stack([v.r for v in T4_rows]))
    scale = np.ones(d + 1)
    scale[-1] = 5.0
    T4 = T4 * B(scale)
    T4H = T4.H
    mu_I4 = B(mu * np.eye(4))
    mu_TtT = (T4H @ T4) * B(mu)

    # Pre-symmetrize and pre-scale stage matrices by exact diagonal g = [1,...,1,5] ONCE per stage!
    g2 = B(scale[:, None] * scale[None, :])
    A5_s = (stage.A[5].sym() * g2 + mu_TtT).sym()
    A1_s = (stage.A[1].sym() * g2).sym()
    A3_s = (stage.A[3].sym() * g2).sym()
    A4_s = (stage.A[4].sym() * g2).sym()
    Sp_s = (prev.S.sym() * g2).sym()

    # Precompute 1D symmetric row-sum vectors for fast exact Gershgorin ball bounds!
    def rowsums(M):
        r_sym = np.maximum(M.r, M.r.T)
        a_sym = np.abs(M.c)
        return M.c, np.sum(r_sym, axis=1), np.sum(a_sym, axis=1), np.sum(a_sym + r_sym, axis=1)

    A5_c, A5_rs, A5_as, _ = rowsums(A5_s)
    A1_c, A1_rs, A1_as, A1_ars = rowsums(A1_s)
    A3_c, A3_rs, A3_as, A3_ars = rowsums(A3_s)
    A4_c, A4_rs, A4_as, A4_ars = rowsums(A4_s)
    Sp_c, Sp_rs, Sp_as, Sp_ars = rowsums(Sp_s)

    # Precompute tail reduction constants (shell indices and loss factors)
    j_sh = n + 1 - H.tail_shift
    tail_val = loss(H, n + 1)
    loss_j = loss(H, j_sh)
    tail_prod = tail_val * loss_j
    shell = np.where(
        np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k_max)] >= j_sh
    )[0]
    ix_K = H.ids[k_max]
    ix_Km1 = H.ids[k_max - 1]
    gK_c, gK_rs, gK_as, gK_ars = rowsums(H.g[k_max].sym())
    gKm1_c, gKm1_rs, gKm1_as, gKm1_ars = rowsums(H.g[k_max - 1].sym())
    h_cap = H.alpha * H.alpha * (k_max + 1) ** 2
    base_c0 = (stage.s + B(stage.R) * stage.bound[0]) * 0.5 + stage.delta
    R_m1_b1 = stage.R * stage.m[1] * stage.bound[1]
    R_m2_b2 = stage.R * stage.m[2] * stage.bound[2]

    eps_cs = 2.0**-32  # exact power-of-2 Cauchy-Schwarz split (~2.33e-10)
    eps_cs_b = B(1.0 + eps_cs)
    inv_eps_fac = 1.0 + 1.0 / eps_cs
    pad_row = (d + 1) * 16.0 * PAD
    K_c = np.empty_like(A5_c)

    bounds = {}
    for pt_str, rho_str in nodes_data:
        t = tuple(F(s) for s in pt_str)
        rho = F(rho_str)
        check(len(t) == 3 and t[0] >= 0 and rho >= 0 and t not in bounds, "node spec")
        x, y, w = map(rational, t)
        r_b = rational(rho)

        # Exact horizontal & vertical tail deductions (identical to reduce_form)
        c0 = base_c0 + r_b * 0.5
        c1 = R_m1_b1 * x
        c2 = R_m2_b2 * exactroot(t[1] ** 2 + t[2] ** 2)
        c_tot = c1 + c2
        check((h_cap - c0 - 2 * c_tot).lower() > 0, "horiz tail")
        C_val = c0 + 3 * c_tot
        p_val = C_val * C_val * tail_prod * (1 - C_val * tail_val).reciprocal()

        # Fast exact symmetric linear combination K_c and exact outward row-sum bound K_rs!
        xc, yc, wc, rc = float(x.c), float(y.c), float(w.c), float(r_b.c)
        ax, ay, aw, ar = abs(xc), abs(yc), abs(wc), abs(rc)
        np.copyto(K_c, A5_c)
        if xc != 0.0:
            K_c += xc * A1_c
        if yc != 0.0:
            K_c += yc * A3_c
        if wc != 0.0:
            K_c += wc * A4_c
        if rc != 0.0:
            K_c += rc * Sp_c
        K_rs = (
            A5_rs
            + ax * A1_rs + float(x.r) * A1_ars
            + ay * A3_rs + float(y.r) * A3_ars
            + aw * A4_rs + float(w.r) * A4_ars
            + ar * Sp_rs + float(r_b.r) * Sp_ars
            + (6.0 * EPS) * (A5_as + ax * A1_as + ay * A3_as + aw * A4_as + ar * Sp_as)
        ) * (1.0 + 16.0 * EPS) + pad_row

        # Deduct horizontal tail blocks on K and K-1
        ct_c, ct_r = float(c_tot.c), float(c_tot.r)
        c2_c, c2_r = float(c2.c), float(c2.r)
        K_c[np.ix_(ix_K, ix_K)] -= ct_c * gK_c
        K_rs[ix_K] += (ct_c * gK_rs + ct_r * gK_ars + (3.0 * EPS) * ct_c * gK_as) * (1.0 + 8.0 * EPS) + EPS * np.sum(np.abs(K_c[ix_K]), axis=1)
        K_c[np.ix_(ix_Km1, ix_Km1)] -= c2_c * gKm1_c
        K_rs[ix_Km1] += (c2_c * gKm1_rs + c2_r * gKm1_ars + (3.0 * EPS) * c2_c * gKm1_as) * (1.0 + 8.0 * EPS) + EPS * np.sum(np.abs(K_c[ix_Km1]), axis=1)

        # Deduct vertical tail diagonal on shell
        p_c, p_r = float(p_val.c), float(p_val.r)
        K_c[shell, shell] -= p_c
        K_rs[shell] += (p_r + EPS * (np.abs(K_c[shell, shell]) + abs(p_c))) * (1.0 + 4.0 * EPS) + PAD

        # Step 1: ONE residual-verified Cholesky K_true >= L L^T + gamma * I
        L, gamma = pd_factor_rowsum(K_c, K_rs, margins=(6.0e-5, 2.0**-15, 2.0**-16, 2.0**-18))

        # Step 2: Fast blocked forward solve L Z ~ T4^T and exact outward ball residual E = T4^T - L Z
        Z = solve_lower_blocked(L, T4H.c, bs=64)
        E_ball = T4H - B(L) @ B(Z)
        E_abs = np.abs(E_ball.c) + E_ball.r
        e_E_sq = float(np.sum(E_abs * E_abs)) * (1.0 + 1.0e-10) + 1.0e-100

        # Step 3: Exact 4x4 S_ball = Z^T Z and integer proposal Y_int (scaled by 2**-28)
        S_ball = B(Z).H @ B(Z)
        S_c = 0.5 * (S_ball.c + S_ball.c.T)
        W_cand = np.linalg.inv(S_c) * (1.0 / (1.0 + 4.0 * eps_cs))
        Y_cand = 0.5 * (W_cand + W_cand.T) - mu * np.eye(4)
        Y_int = np.array([[int(round(float(val) * Y_SCALE)) for val in row] for row in Y_cand], dtype=object)
        for i in range(4):
            for j_i in range(i + 1, 4):
                Y_int[j_i, i] = Y_int[i, j_i]
        check(all(abs(v) < 2**53 for row in Y_int for v in row), "Y_int float64 exactness")

        # Step 4: Certify W > 0, W - (1+eps_cs) W S W > 0 (4x4), and (1+1/eps_cs)*||E||_F^2*||W||_F < gamma!
        W_ball = B(np.array(Y_int, dtype=float) * (2.0**-28)) + mu_I4
        pd_factor(W_ball, margins=(2.0**-10, 2.0**-15, 2.0**-20, 2.0**-25))
        pd_factor(W_ball - eps_cs_b * (W_ball @ S_ball @ W_ball),
                  margins=(2.0**-24, 2.0**-28, 2.0**-32, 2.0**-36, 2.0**-40))
        W_abs = np.abs(W_ball.c) + W_ball.r
        W_fro_u = float(np.sqrt(np.sum(W_abs * W_abs))) * (1.0 + 1.0e-10)
        check(inv_eps_fac * e_E_sq * W_fro_u < gamma, "Schur residual check failed")

        bounds[t] = Y_int
    leaves = check_moment_cover(bounds)
    return len(bounds), leaves


def close_tails_basin(H, R_val, matrix, harmonic, charge, delta_eff):
    """Exact horizontal and vertical tail deduction for an inner-basin cell LMI."""
    c0 = B(R_val * 0.5) + rational(delta_eff)
    if harmonic == 0:
        # k=0 stress acts diagonally in harmonic k (zero cross-harmonic coupling to k > K!)
        # Horizontal tail k > K needs alpha^2 (K+1)^2 - c0 - charge > 0
        check((H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - charge).lower() > 0, "basin k=0 horiz tail")
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        C = c0 + charge
    else:
        check((H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - 2 * charge).lower() > 0, "basin horiz tail")
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        for k in range(H.K - harmonic + 1, H.K + 1):
            patch(lowered, H.ids[k], H.ids[k], -charge * H.g[k])
        C = c0 + 3 * charge
    first = H.N + 1 - H.tail_shift
    tail = loss(H, H.N + 1)
    cost = C * C * tail * loss(H, first) * (1 - C * tail).reciprocal()
    degrees = np.r_[np.arange(1, H.N + 1), np.tile(np.arange(2, H.N + 1), 2 * H.K)]
    shell = np.where(degrees >= first)[0]
    diagonals = lowered[shell, shell] - cost
    lowered.c[shell, shell] = diagonals.c
    lowered.r[shell, shell] = diagonals.r
    return lowered


def basin_identities_spec(modes, K, N, id_deg):
    """Deterministic R-even zero-sum identity specification matching inner_basin_opt.py!
    Each identity is a list of tuples (target_mode_idx, scale_rat, mom_mode_idx, mom_phase, free_k, free_phase, free_j).
    """
    m = len(modes)
    n0 = min(2 * id_deg, N)
    nk = min(id_deg, N - 1)
    specs = []
    # 1. Self-mode mean flow (p_a >= 1): R-even iff j even (0, 2, 4, ...)
    for a in range(m):
        pa = modes[a]["k"]
        if pa >= 1:
            for j in range(0, n0, 2):
                specs.append([(a, F(1), a, 1, 0, 0, j)])
    # 2. Pairwise (a < b)
    for a in range(m):
        pa = modes[a]["k"]
        ea = F(modes[a]["eta"])
        for b in range(a + 1, m):
            pb = modes[b]["k"]
            eb = F(modes[b]["eta"])
            if pa == 0 and pb == 0:
                for j in range(1, n0, 2):
                    specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
            elif pa == 0 and pb >= 1:
                for j in range(nk):
                    specs.append([
                        (b, F(1) / eb, a, 0, pb, 0, j),
                        (a, F(-1) / ea, b, 0, pb, 0, j),
                        (a, F(-1) / ea, b, 1, pb, 1, j),
                    ])
            else:
                r = pb - pa
                if r == 0:
                    for j in range(1, n0, 2):
                        specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
                    for j in range(0, n0, 2):
                        specs.append([(a, F(1) / ea, b, 1, 0, 0, j), (b, F(1) / eb, a, 1, 0, 0, j)])
                elif r <= K:
                    for j in range(nk):
                        specs.append([
                            (a, F(1) / ea, b, 0, r, 0, j),
                            (a, F(1) / ea, b, 1, r, 1, j),
                            (b, F(-1) / eb, a, 0, r, 0, j),
                            (b, F(1) / eb, a, 1, r, 1, j),
                        ])
                rs = pa + pb
                if rs <= K:
                    for j in range(nk):
                        specs.append([
                            (a, F(1) / ea, b, 0, rs, 0, j),
                            (a, F(1) / ea, b, 1, rs, 1, j),
                            (b, F(-1) / eb, a, 0, rs, 0, j),
                            (b, F(-1) / eb, a, 1, rs, 1, j),
                        ])
    return specs


def verify_basin(H, R_val, data):
    """Rigorous outward ball-arithmetic certification of multi-mode + odd k=0 inner decay basin
    at BOTH r = R_val and r = 0!"""
    modes = data["modes"]
    delta = F(data["delta"])
    radius = F(data["radius"])
    id_deg = int(data["id_deg"])
    check(radius > 0 and delta > 0 and len(modes) >= 1, "basin header")
    mode_ks = [int(md["k"]) for md in modes]
    check(mode_ks == sorted(mode_ks) and all(0 <= k_m <= min(H.K, 3) for k_m in mode_ks), "mode k order/range")
    m = len(modes)

    # 1. Build H_in, P_occ, B(R), B(0), raw stresses, sups, and moments
    H_in = blank(H.dim)
    P_occ = blank(H.dim)
    B_Re = blank(H.dim)
    B_0 = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
        patch(B_Re, ix, ix, H.proj[k] + R_val * H.l[k].sym() - rational(delta) * H.g[k])
        patch(B_0, ix, ix, H.proj[k] - rational(delta) * H.g[k])

    moms = {}
    stress = []
    sups = []
    etas = []
    ws = []
    for a, md in enumerate(modes):
        p = int(md["k"])
        eta = F(md["eta"])
        w_occ = F(md["w_occ"])
        check(-1 < eta < 0 and w_occ > 0, "mode eta/w_occ")
        etas.append(eta)
        ws.append(w_occ)
        ix = H.ids[p]
        G = H.g[p]
        if p == 0:
            co = vec(md["coeff"])
            check(len(co.c) <= (H.d - 1) // 2, "k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            moms[(a, 0)] = (ix, mom)
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
            patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
            t0 = H.diff[0] @ v
            dB = rational(eta) * outer(mom, t0).sym()
            patch(B_Re, ix, ix, dB)
            patch(B_0, ix, ix, dB)
            S0, sup0 = H.stress_k0(v)
            stress.append(S0)
            sups.append(sup0)
        else:
            co = vec(md["coeff"])
            check(len(co.c) <= H.d - 4 and p <= H.K, "kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                moms[(a, ph)] = (ix, mom)
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
                patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
                tRe = H.diff[p] @ v + R_val * (H.l[p].H @ v)
                t0 = H.diff[p] @ v
                patch(B_Re, ix, ix, rational(eta) * outer(mom, tRe).sym())
                patch(B_0, ix, ix, rational(eta) * outer(mom, t0).sym())
            re_m, _, sup_p = H.stress(p, co)
            stress.append(re_m[:-1, :-1])
            sups.append(sup_p)

    # 2. Certify 0 < P_occ < H_in (so 0 <= P_occ(u) / H_in(u) < 1 everywhere in L^2!)
    for k in range(min(H.K, 3) + 1):
        ix = H.ids[k]
        pd(H_in[np.ix_(ix, ix)] - P_occ[np.ix_(ix, ix)])
        # Also certify H_in > 0 (implied by H_in - P_occ > 0 and P_occ >= 0!)

    # 3. Certify linear decay at r = 0 and r = R_val
    pd(close_tails_basin(H, 0, B_0, 1, B(0.0), delta))
    pd(close_tails_basin(H, R_val, B_Re, 1, B(0.0), delta))

    # 4. Apply exact polynomial zero-sum identities (zero tail coupling!)
    specs = basin_identities_spec(modes, H.K, H.N, id_deg)
    theta_ints = data["theta"]
    check(len(theta_ints) == len(specs), f"theta len {len(theta_ints)} != {len(specs)}")
    corr = [blank(H.dim) for _ in range(m)]
    for coeff_int, terms in zip(theta_ints, specs):
        if coeff_int == 0:
            continue
        for target, sc_rat, mom_a, mom_ph, fk, fph, fj in terms:
            ix_m, mom_v = moms[(mom_a, mom_ph)]
            col_idx = H.ids[fk][fph * (H.N - 1) + fj] if fk >= 1 else H.ids[0][fj]
            val = mom_v * rational(sc_rat * F(coeff_int, ID_SCALE))
            patch(corr[target], ix_m, np.array([col_idx]), B(val.c[:, None], val.r[:, None]))
    for a in range(m):
        stress[a] = (stress[a] + corr[a].sym()).sym()

    # 5. Certify every occupation cell [low, high] covering [0, 1]
    low = F(0)
    n_checks = 0
    for cell in data["cells"]:
        high = F(cell["high"])
        alphas = [F(x) for x in cell["alpha"]]
        sigmas = [F(x) for x in cell["sigma"]]
        check(len(alphas) == m and len(sigmas) == m and low < high <= 1, "cell dims")
        check(all(a >= 0 for a in alphas) and all(s > 0 for s in sigmas), "cell signs")
        # Exact cell Cauchy-Schwarz contraction with finite-time safety margin 2**-28
        lhs_cs = (R_val * (radius + F(1, 2**28))) ** 2 * high * sum(
            (etas[a] * sigmas[a]) ** 2 / ws[a] for a in range(m)
        )
        check(lhs_cs < 1, f"cell CS failed: {float(lhs_cs):.6f} >= 1")
        for a in range(m):
            pa = int(modes[a]["k"])
            al = alphas[a]
            inv_sig = rational(F(1) / sigmas[a])
            base_cell = B_Re + rational(al) * (rational(low) * H_in - P_occ)
            # Check +stress[a]
            mat_p = base_cell + inv_sig * stress[a]
            pd(close_tails_basin(H, R_val, mat_p, pa, inv_sig * sups[a], delta + al * low))
            n_checks += 1
            if pa == 0:
                # k=0 has no phase rotation: must explicitly check BOTH +C_0 and -C_0!
                mat_m = base_cell - inv_sig * stress[a]
                pd(close_tails_basin(H, R_val, mat_m, pa, inv_sig * sups[a], delta + al * low))
                n_checks += 1
        low = high
    check(low == 1, "cells did not reach 1")
    return n_checks, H_in


def verify_containment(H, last_stage, H_in, radius_str, lam_str):
    """Exact infinite-dimensional S-lemma containment proof:
        2 Q_out(u) <= b_last^2  ==>  u^T H_in u <= r_loc^2.
    For k >= 4, H_in_k = G_k = P_out_k and lam > 1 => (lam - 1) G_k > 0 identically!
    For k = 1, 2, 3, check lam * P_out_k - H_in_k > 0 on the full finite harmonic block
    (off-support modes satisfy (lam - 1) G_k > 0 identically!).
    For k = 0, check the (N+1)x(N+1) homogenized S-lemma matrix > 0!
    """
    lam = F(lam_str)
    r_loc = F(radius_str)
    check(lam > 1 and r_loc > 0, "containment lam/r_loc")
    lam_b = rational(lam)
    r2_b = rational(r_loc * r_loc)

    # Harmonics k = 1, 2, 3: P_out_k = 2 * last_stage.S[k, k]
    for k in (1, 2, 3):
        ix = H.ids[k]
        P_out_k = last_stage.S[np.ix_(ix, ix)] * 2.0
        H_in_k = H_in[np.ix_(ix, ix)]
        pd(lam_b * P_out_k - H_in_k)

    # Harmonic k = 0 + constant:
    # lam * (||u_0 + W||^2 - b^2) + r_loc^2 - u_0^T H_in_0 u_0 > 0
    i0 = H.ids[0]
    N = H.N
    M0 = blank(N + 1)
    G0 = H.g[0]
    H_in_0 = H_in[np.ix_(i0, i0)]
    gw = G0 @ last_stage.w
    ww = last_stage.w @ gw
    patch(M0, np.arange(N), np.arange(N), lam_b * G0 - H_in_0)
    z = B(np.eye(N + 1)[N])
    patch(M0, np.arange(N + 1), np.arange(N + 1),
          outer(z, scatter(2.0 * lam_b * gw, N + 1, np.arange(N))).sym()
          + outer(z, z) * (r2_b + lam_b * (ww - last_stage.b * last_stage.b)))
    pd(M0)
    return True


def verify_all(data):
    t0 = time.time()
    R_val = F(4194305,8192)
    check(F.from_float(float(R_val)) == R_val, "dyadic endpoint")
    N = int(data["N"])
    d_deg = int(data["d"])
    Ks_needed = sorted({int(st["K"]) for st in data["chain"]} | {int(data["K"])})
    forms_by_K = {K_v: Forms(N, K_v, d_deg) for K_v in Ks_needed}
    H_base = forms_by_K[int(data["K"])]

    # 1. Outer absorbing chain (both r = R_val and r = 0 diffusive endpoint)
    prev_by_K = {K_v: None for K_v in Ks_needed}
    total_nodes = 0
    for idx, spec in enumerate(data["chain"], 1):
        K_st = int(spec["K"])
        row = spec["row"]
        stages_now = {
            K_v: Stage(forms_by_K[K_v], R_val, prev_by_K[K_v], row)
            for K_v in Ks_needed
        }
        stage = stages_now[K_st]
        prev_st = prev_by_K[K_st]

        # Diffusive endpoint r = 0
        r0_rho = F(spec["r0_rho"])
        check(r0_rho >= 0, "r0_rho >= 0")
        if r0_rho == 0:
            pd(reduce_form(stage, stage.E, B(0.0), B(0.0), B(0.0), B(0.0)))
        else:
            check(prev_st is not None, "r0_rho requires prev")
            r0_b = rational(r0_rho)
            pd(reduce_form(stage, stage.E + prev_st.S * r0_b, B(0.0), r0_b, B(0.0), B(0.0)))

        # Endpoint r = R_val
        kind = spec["kind"]
        if kind == "pureW":
            check(idx == 1 and row[5] == 0 and row[6] == 0, "Stage 1 spec")
            pd(reduce_form(stage, stage.A[5], B(R_val), B(0.0), B(0.0), B(0.0)))
            total_nodes += 1
            print(f"Stage {idx:2d} [pureW  K={K_st}]: verified (r=0 and r={R_val})", file=sys.stderr, flush=True)
        elif kind == "poly2":
            check(idx == 2 and row[6] == 0 and prev_st is not None, "Stage 2 spec")
            rhos = [F(s) for s in spec["rhos"]]
            check(len(rhos) == 2 and all(r >= 0 for r in rhos), "Stage 2 rhos")
            for x_i, r_f in zip((0, 1), rhos):
                x_b = B(float(x_i))
                r_b = rational(r_f)
                A_v = stage.A[5] + stage.A[1] * x_b + prev_st.S * r_b
                c1 = R_val * stage.m[1] * stage.bound[1] * x_b
                pd(reduce_form(stage, A_v, B(R_val), r_b, c1, B(0.0)))
            total_nodes += 2
            print(f"Stage {idx:2d} [poly2  K={K_st}]: verified 2 vertices (r=0 and r={R_val})", file=sys.stderr, flush=True)
        elif kind == "bern3d":
            check(prev_st is not None, "bern3d requires prev")
            n_nodes, n_leaves = verify_stage_bern3d(stage, prev_st, spec["nodes"])
            total_nodes += n_nodes
            print(f"Stage {idx:2d} [bern3d K={K_st}]: verified {n_nodes} nodes, {n_leaves} terminal boxes", file=sys.stderr, flush=True)
        else:
            raise ArithmeticError(f"unknown stage kind: {kind}")

        for K_v, st_obj in stages_now.items():
            prev_by_K[K_v] = st_obj

    # 2. Inner decay basin (both r = R_val and r = 0)
    n_basin, H_in = verify_basin(H_base, R_val, data["basin"])
    print(f"Inner basin [K={H_base.K}]: verified {n_basin} cell LMIs + r=0 & r={R_val} linear decay, radius={data['basin']['radius']}", file=sys.stderr, flush=True)

    # 3. Exact infinite-dimensional S-lemma containment (last outer stage -> inner basin)
    verify_containment(H_base, prev_by_K[H_base.K], H_in, data["basin"]["radius"], data["containment_lam"])
    print(f"Containment: verified infinite-dim S-lemma with lam={data['containment_lam']} (total {total_nodes} outer nodes, {time.time()-t0:.1f}s)", file=sys.stderr, flush=True)
    return R_val


PAYLOAD_XZ_B64 = """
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
+ejHWUHQuYJ/kEg9nskXzw43QCefCa7T2MS7L9018RUckn++gC1Pm0QFAcsruVrDP9vKxodi/5i1y04g7zSNO4SEstxBZMl/v4oo
iqMnng0HeO7BRY8Mop1tbSlS5ykzpRZac5uL9J0x4rZEr1ox4gQY7QLb2rC7cIbwueOqCVckp3Mj0xk89erJ4QDvC8UhCVbsyMLy
84Q+TGGLNwbWXMk8op2psHMaXfXz/dYB96zBeld2zTrM7wZWpSOMZiGCMiEPRkuYnTyAc/4q6i/rBzs+hT5IuUKMccwbTkujpChX
5jBkJ+cswA2nEtO9ssid0MIEmGRPNrBsoZfBQqT/bclt0fASGOwPNGunxGFdtkONcFfrPutXJdmZhlMMZr6Fw0rEJNfHXTxF8Rdw
mB4XlZFtZNs6/7mPu+VVvNEVMUXEShd3XHY6zS1D9cnPFhixvVbj3K/uhIY40RWxz1wAi93AOENeom6gUcAdEPOQSPU2fgdaDVcN
DUfhlMMQN2DE/MOq72M3080lvzplcmLzYjMdp5Pa2ODiq5vA39LjQsYZ6gWWdqHjpr8GoWXXVkjGPTW2YRIDD8Z3oMMixH1mWBeo
fqQFvqECrZS16NoPus/25XfHZ0jDv3N25BAM4LqbA2/FH1Jgt5WkD0c3r7WOfyoL8EyAtpZzatVJoRC1thAeb1e29wbCQNHgF4rt
gEKD1oSbHG7Di5wK7F/ImRaplnQloLB6GJUtSU2cdP2PiL0icsO/HxMH/KobT77v2Pj2m1l+MZvQwCfzfYV1oHovcDFQbXvXh9aA
1rrSbG/AeInR8QfaH5SsF1GrM/4oA99/I0gnFUfK3HEs5EAEhhpWWCqbysjGdpRaEJG8Ftah0kSCm5e+s8g9ZYNuA8fsp2WbmvF+
FkIaVTXAqgTEC8PIHHFjNUGhcGMMH0IiUZbiijjd+QW1dMox/f2aDHY9FcVJQcxZwA3MmcwI6HTb5Ya5vFYCVredhmzBY0kd+/W6
aPrUzBlmGPVbYPJ4JrSQV++bVknk74HJ/FMotWUZZ16aO15BD+9wfAfw0xjibn35jBdcu/OTA2qFLOKdLYhvcBtsWBZEtNW0PX1b
HNE1aDehtCs209tmSLuWp93JL/iJcr0Wb6gxmLou6NOkBzY3h58Pib8dxdeaEUyKdrg1/vVE5tLNix1TZy//wExnQ8DhmGd6nFCP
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
"""


def main():
    raw = lzma.decompress(base64.b64decode(PAYLOAD_XZ_B64))
    data = json.loads(raw.decode("utf-8"))
    R_val = verify_all(data)
    print(json.dumps({"interval": ["0", str(F(1)/R_val)]}))


if __name__ == "__main__":
    main()
