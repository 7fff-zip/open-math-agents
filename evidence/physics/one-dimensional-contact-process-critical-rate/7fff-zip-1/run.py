# Modified by 7fff-zip from TataSatyaPratheek https://github.com/lefttosolve2/open-math-agents/pull/292847 (Apache-2.0). Finer dyadic rate and explicit exact-product guards.
"""Extinction of the one-dimensional contact process at infection rate LAM = P/2^12 = 6683/4096.

Adapted from the Apache-2.0 contribution of Vigants (open-math-agents PR #288286, commit b3750de0461839d965cf616eb179fe65ad61fe3e), whose proof, search and verifier
are used unchanged. Changes here: the rate (417/256 -> 6683/4096), and memory only (drift_site/Lazy rebuild the transfer
matrices site by site instead of storing them, the search state and coordinate temporaries are freed). README.md.

Part A (search) proposes a potential h (a matrix product) and metrics. Nothing in it is trusted.
Part B (dyadic, drift, bounds, cover) rounds h to exact dyadic numbers and proves drift < 0 for all 2^N window words,
using only the standard error bound for floating-point inner products. README.md has the proof.
"""
import os
for _k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_k] = "1"
import json
import sys
import time
from fractions import Fraction

import numpy as np

N = 140                 # window length
P = 6683                 # infection rate LAM = 6683/4096 = 1.631591796875
LAM = P / 4096.0         # exact in binary64
CHI = 72                # rank of the potential
T01, T11 = 0.11, 0.55   # Markov weight used by the search only
DEPTH = 12              # prefix length for which the metrics are tuned
STEPS, GOOD, BUDGET = 30, 0.42, 230.0   # metrics: largest number of updates, mean square to stop at, seconds
LIMIT = 3e7             # largest number of prefixes
T0 = time.time()


def log(*a):
    print("[%4.0fs]" % (time.time() - T0), *a, file=sys.stderr, flush=True)


# ---------------------------------------------------------------- Part A: untrusted search
def operator(n, l):
    """Generator A of the window chain as a matrix-product operator (left, out bit, in bit, right).

    Channels: 0 finished, 1 nothing placed yet, 2 occupied left neighbour placed, 3 birth placed (its right
    neighbour must be occupied), 4/5 edge advance, 6/7 edge drop. A leading zero drops at rate one here."""
    I, O = np.eye(2), np.diag([0.0, 1.0])
    D = np.array([[0.0, 0.0], [1.0, -1.0]])
    F = l * np.array([[-1.0, 1.0], [0.0, 0.0]])
    W = np.zeros((8, 2, 2, 8))
    W[0, :, :, 0] = W[1, :, :, 1] = I
    W[1, :, :, 0] = D
    W[1, :, :, 2] = W[3, :, :, 0] = O
    W[1, :, :, 3] = W[2, :, :, 0] = F
    for b in range(2):
        for c in range(2):
            W[4 + b, c, b, 4 + c] = W[6 + b, b, c, 6 + c] = 1
    s = np.zeros((1, 2, 2, 8))
    s[0, 1, 1, 1] = s[0, 1, 1, 2] = s[0, 1, 0, 0] = 1
    s[0, 1, 1, 0] = -1 - l
    s[0, 1, 1, 5] = l
    s[0, 0, 0, 0] = -1
    s[0, 0, 0, 6] = s[0, 0, 1, 7] = 1
    e = np.zeros((8, 2, 2, 1))
    e[0, :, :, 0], e[1, :, :, 0], e[2, :, :, 0], e[3, :, :, 0] = I, D + F, F, O
    for b in range(2):
        e[4 + b, :, b, 0] = 1
        e[6 + b, b, 1, 0] = 1
    return [s] + [W] * (n - 2) + [e]


def gmres(op, pre, b, x, m, tol):
    r = b - op(x)
    beta, nb = np.linalg.norm(r), np.linalg.norm(b) + 1e-300
    if beta <= tol * nb:
        return x
    V, Z, H = [r / beta], [], np.zeros((m + 1, m))
    for j in range(m):
        Z.append(pre(V[j]))
        w = op(Z[j])
        for _ in range(2):
            for i in range(j + 1):
                c = V[i] @ w
                H[i, j] += c
                w = w - c * V[i]
        H[j + 1, j] = np.linalg.norm(w)
        e = np.zeros(j + 2)
        e[0] = beta
        y = np.linalg.lstsq(H[: j + 2, : j + 1], e, rcond=None)[0]
        if np.linalg.norm(H[: j + 2, : j + 1] @ y - e) <= tol * nb or H[j + 1, j] < 1e-14 * beta:
            break
        V.append(w / H[j + 1, j])
    for c, z in zip(y, Z):
        x = x + c * z
    return x


def sym(a):
    return (a + a.T) / 2


def low(G):
    return np.linalg.cholesky(G + 1e-14 * np.trace(G) / len(G) * np.eye(len(G)))


class Solver:
    """Galerkin solution of A h + (rewards) + v = 0, one or two sites at a time, in L2 of a Markov chain."""

    def __init__(s, n, l):
        s.n, s.l, s.W = n, l, operator(n, l)
        s.T = np.array([[1 - T01, T01], [1 - T11, T11]])
        s.pi = np.array([1 - T11, T01]) / (1 - T11 + T01)
        s.U = [np.ones((1, 2, 1)) for _ in range(n)]
        s.L, s.R = [None] * (n + 1), [None] * (n + 1)
        o4, o3, o2 = np.ones((2, 1, 1, 1)), np.ones((2, 1, 1)), np.ones((2, 1))
        s.L[0], s.R[n] = (o4, o3, o2, o2), (o4, o3, o2)
        s.v = s.shift = 0.0
        for i in range(n - 1, 0, -1):
            s.canon_r(i)
            s.up_r(i)

    def reward(s, i):
        return np.array([-1.0, s.l]) if i == 0 else np.ones(2)

    def canon_r(s, i):
        U = s.U[i]
        b = U.shape[2]
        B = [low(s.R[i + 1][1][q]) for q in (0, 1)]
        Q, r = np.linalg.qr(np.concatenate([np.sqrt(s.pi[q]) * (U[:, q] @ B[q]) for q in (0, 1)], 1).T)
        s.U[i] = np.stack([np.linalg.solve(B[q].T, Q[q * b:(q + 1) * b]).T / np.sqrt(s.pi[q]) for q in (0, 1)], 1)
        s.U[i - 1] = np.tensordot(s.U[i - 1], r.T, (2, 0))

    def canon_l(s, i):
        U = s.U[i]
        a = U.shape[0]
        B = [low(s.L[i][1][q]) for q in (0, 1)]
        Q, r = np.linalg.qr(np.concatenate([np.sqrt(s.pi[q]) * (B[q].T @ U[:, q]) for q in (0, 1)], 0))
        s.U[i] = np.stack([np.linalg.solve(B[q].T, Q[q * a:(q + 1) * a]) / np.sqrt(s.pi[q]) for q in (0, 1)], 1)
        s.U[i + 1] = np.tensordot(r, s.U[i + 1], (1, 0))

    def up_r(s, i):
        U, W, T = s.U[i], s.W[i], s.T
        R, G, g = s.R[i + 1]
        out = np.zeros((2, U.shape[0], W.shape[0], U.shape[0]))
        RU = np.einsum("qbwc,asc->qbwas", R, U, optimize=True)
        for a, o, c, d in zip(*np.nonzero(W)):
            out[o][:, a, :] += W[a, o, c, d] * (U[:, o] @ RU[o][:, d, :, c])
        GG = np.stack([U[:, o] @ G[o] @ U[:, o].T for o in (0, 1)])
        s.R[i] = (np.tensordot(T, out, (1, 0)), np.tensordot(T, GG, (1, 0)), T @ np.stack([U[:, o] @ g[o] for o in (0, 1)]))

    def up_l(s, i):
        U, W, T = s.U[i], s.W[i], s.T
        L, G, g, f = s.L[i]
        out = np.zeros((2, U.shape[2], W.shape[3], U.shape[2]))
        LU = np.einsum("qawc,csb->qawsb", L, U, optimize=True)
        for a, o, c, d in zip(*np.nonzero(W)):
            out[o][:, d, :] += W[a, o, c, d] * (U[:, o].T @ LU[o][:, a, c, :])
        GG = np.stack([U[:, o].T @ G[o] @ U[:, o] for o in (0, 1)])
        gg = np.stack([g[o] @ U[:, o] for o in (0, 1)])
        ff = np.stack([s.reward(i)[o] * (f[o] @ U[:, o]) for o in (0, 1)])
        s.L[i + 1] = (np.tensordot(T, out, (1, 0)), np.tensordot(T, GG, (1, 0)), T @ gg, T @ ff)

    def local(s, i, two, x, tol):
        """Implicit step (A - shift) x_new = -rewards - v - shift x_old projected on the current environment."""
        Lc, Gl, gl, fl = s.L[i]
        j = i + 2 if two else i + 1
        Rc, Gr, gr = s.R[j]
        W, F = s.W[i], s.reward(i)
        a, b = Gl.shape[1], Gr.shape[1]
        if two:
            W = np.tensordot(W, s.W[i + 1], (3, 0)).transpose(0, 1, 3, 2, 4, 5).reshape(W.shape[0], 4, 4, -1)
            fo, la = np.array([0, 0, 1, 1]), np.array([0, 1, 0, 1])
            p = np.array([s.pi[u] * s.T[u, v] for u in (0, 1) for v in (0, 1)])
            F = F[fo]
        else:
            fo = la = np.array([0, 1])
            p = s.pi
        d, sp = len(p), np.sqrt(p)
        Bl, Br = [low(G) for G in Gl], [low(G) for G in Gr]
        iBl, iBr = [np.linalg.inv(B) for B in Bl], [np.linalg.inv(B) for B in Br]
        keys = {}
        for w, o, c, r in zip(*np.nonzero(W)):
            keys.setdefault((o, c, r), []).append((w, W[w, o, c, r]))
        K = sorted(keys, key=lambda k: (k[0], k[2], k[1]))
        LM = np.stack([sp[o] / sp[c] * iBl[fo[o]] @ sum(v * Lc[fo[o]][:, w, :] for w, v in keys[(o, c, r)]) @ iBl[fo[c]].T
                       for o, c, r in K])
        kc = np.array([k[1] for k in K])
        grp = sorted({(k[0], k[2], la[k[1]]) for k in K})
        idx = [[q for q, k in enumerate(K) if (k[0], k[2], la[k[1]]) == g] for g in grp]
        RM = np.stack([iBr[lc] @ Rc[la[o]][:, r, :].T @ iBr[la[o]].T for o, r, lc in grp])

        def H(X):
            Tm = LM @ X[kc]
            S = np.stack([Tm[ix].sum(0) for ix in idx]) @ RM
            Y = -s.shift * X
            for (o, _, _), y in zip(grp, S):
                Y[o] += y
            return Y

        g = np.stack([sp[o] * np.outer(iBl[fo[o]] @ gl[fo[o]], iBr[la[o]] @ gr[la[o]]) for o in range(d)])
        f = np.stack([sp[o] * F[o] * np.outer(iBl[fo[o]] @ fl[fo[o]], iBr[la[o]] @ gr[la[o]]) for o in range(d)])
        M = d * a * b
        zero = lambda m: (np.zeros(m), np.eye(m))
        EL = [np.linalg.eigh(sym(iBl[q] @ Lc[q][:, 0, :] @ iBl[q].T)) if i > 0 else zero(a) for q in (0, 1)]
        ER = [np.linalg.eigh(sym(iBr[q] @ Rc[q][:, 1, :] @ iBr[q].T)) if j < s.n else zero(b) for q in (0, 1)]
        VL, VR = np.stack([EL[q][1] for q in fo]), np.stack([ER[q][1] for q in la])
        den = np.stack([np.minimum(EL[fo[o]][0][:, None] + ER[la[o]][0][None, :], 0) - 1.5 for o in range(d)])
        VLt, VRt = VL.transpose(0, 2, 1), VR.transpose(0, 2, 1)
        op = lambda z: np.append((H(z[:M].reshape(d, a, b)) + z[M] * g).ravel(), g.ravel() @ z[:M])
        pre = lambda z: np.append((VL @ ((VLt @ z[:M].reshape(d, a, b) @ VR) / den) @ VRt).ravel(), z[M])
        X0 = np.stack([sp[o] * Bl[fo[o]].T @ x[:, o] @ Br[la[o]] for o in range(d)])
        X0 = X0 - (g * X0).sum() / (g * g).sum() * g
        z = gmres(op, pre, np.append((-f - s.shift * X0).ravel(), 0.0), np.append(X0.ravel(), s.v), 25, tol)
        s.v, X = z[M], z[:M].reshape(d, a, b)
        raw = [iBl[fo[o]].T @ X[o] @ iBr[la[o]] / sp[o] for o in range(d)]
        return np.stack(raw, 1), Bl, Br, iBl, iBr

    def split(s, i, res, chi, right):
        x, Bl, Br, iBl, iBr = res
        a, _, b = x.shape
        q = np.sqrt(s.pi)
        Y = np.concatenate([np.concatenate([q[u] * q[v] * Bl[u].T @ x[:, 2 * u + v] @ Br[v] for v in (0, 1)], 1)
                            for u in (0, 1)], 0)
        Q, S, V = np.linalg.svd(Y, full_matrices=False)
        k = max(1, min(chi, int((S > 1e-12 * S[0]).sum())))
        A = np.stack([iBl[u].T @ Q[u * a:(u + 1) * a, :k] / q[u] for u in (0, 1)], 1)
        B = np.stack([V[:k, v * b:(v + 1) * b] @ iBr[v] / q[v] for v in (0, 1)], 1)
        if right:
            s.U[i], s.U[i + 1] = A, S[:k, None, None] * B
            s.up_l(i)
        else:
            s.U[i], s.U[i + 1] = A * S[:k], B
            s.up_r(i + 1)

    def sweep(s, chi, tol, two):
        n = s.n
        if two:
            for right in (True, False):
                for i in range(n - 1) if right else range(n - 2, -1, -1):
                    x = np.tensordot(s.U[i], s.U[i + 1], (2, 0))
                    s.split(i, s.local(i, True, x.reshape(x.shape[0], 4, -1), tol), chi, right)
            return
        for i in range(n):
            s.U[i] = s.local(i, False, s.U[i], tol)[0]
            if i < n - 1:
                s.canon_l(i)
                s.up_l(i)
        for i in range(n - 1, -1, -1):
            s.U[i] = s.local(i, False, s.U[i], tol)[0]
            if i > 0:
                s.canon_r(i)
                s.up_r(i)


def regauge(M, p, q, tol):
    """Balanced truncated gauge of the product of M[i][b], cutting singular values below tol."""
    n, w, w2 = len(M), np.sqrt([1 - p, p]), np.sqrt([1 - q, q])
    r, C = np.ones((1, 1)), []
    for A in M[:-1]:
        Q, r2 = np.linalg.qr(np.concatenate([w[b] * (r @ A[b]) for b in (0, 1)], 0))
        C.append(np.stack(np.split(Q, 2)) / w[:, None, None])
        r = r2
    C.append(np.stack([r @ M[-1][b] for b in (0, 1)]))
    Z, out = np.ones((1, 1)), [None] * n
    for i in range(n - 1, 0, -1):
        Q, S, Y = np.linalg.svd(np.concatenate([w2[b] * (C[i][b] @ Z) for b in (0, 1)], 1), full_matrices=False)
        k = max(1, int((S > tol).sum()))
        g = np.sqrt(S[:k])
        out[i] = np.stack(np.split(g[:, None] * Y[:k], 2, axis=1)) / w2[:, None, None]
        Z = Q[:, :k] * g
    out[0] = np.stack([C[0][b] @ Z for b in (0, 1)])
    return out


def coordinates(M, p, q, floor):
    """Matrices C[i][b] and L[i] with L_i M_i(b) = C_i(b) L_{i+1} up to rounding, L_0 = L_n = 1, so that c_i = L_i t_i
    follows the chain C when t_i follows the chain M. Nothing is truncated; balancing factors stay above floor."""
    n, w, w2 = len(M), np.sqrt([1 - p, p]), np.sqrt([1 - q, q])
    R, K = [np.ones((1, 1))], []
    for j in range(n - 1):
        A = M[j]
        Q, r = np.linalg.qr(np.concatenate([w[b] * (R[-1] @ A[b]) for b in (0, 1)], 0))
        K.append(np.stack(np.split(Q, 2)) / w[:, None, None])
        R.append(r)
    K.append(np.stack([R[-1] @ M[n - 1][b] for b in (0, 1)]))
    C, L, U, g = [None] * n, [np.ones((1, 1))] * (n + 1), np.ones((1, 1)), np.ones(1)
    for i in range(n - 1, 0, -1):
        X = [K[i][b] @ U * g for b in (0, 1)]
        K[i] = None                                       # each K[i] is used once; freeing it saves memory
        U, S, _ = np.linalg.svd(np.concatenate([w2[b] * X[b] for b in (0, 1)], 1), full_matrices=True)
        g = np.maximum(np.sqrt(np.concatenate([S, np.zeros(len(U) - len(S))])), floor)
        C[i] = np.stack([(U / g).T @ x for x in X])
        L[i] = (U / g).T @ R[i]
        R[i] = None
    C[0] = np.stack([K[0][b] @ U * g for b in (0, 1)])
    return C, L


def join(Y, Z, M, want_q, images=None):
    """Smallest Q >= Y, Z in the metric M, and the image of the corresponding split of M."""
    L = np.linalg.cholesky(M)
    d, U = np.linalg.eigh(L.T @ (Y - Z) @ L)
    k = int((d <= 0).sum())
    Q = new = None
    if want_q:
        if len(d) - k <= k:
            t = np.linalg.solve(L.T, U[:, k:] * np.sqrt(d[k:]))
            Q = Z + t @ t.T
        else:
            t = np.linalg.solve(L.T, U[:, :k] * np.sqrt(-d[:k]))
            Q = Y + t @ t.T
        Q = sym(Q)
    if images is not None:
        G = L @ U
        a, b = G[:, k:].T @ images[0], G[:, :k].T @ images[1]
        new = a.T @ a + b.T @ b
    return Q, new


def prefixes(C, k):
    P = np.ones((1, 1))
    for A in C[:k]:
        P = np.concatenate([P @ A[0], P @ A[1]])
    return P


def metrics(C, c, depth, steps, budget, p=0.5, e=0.7, reg=1e-2):
    """Metrics for the bounds at sites depth .. n-1, tuned for the prefixes of length depth that are hard to bound.

    Alternate backward joins with a forward update of the metrics (the dual variables of the bound)."""
    unit = lambda x: x * len(x) / np.trace(x) + reg * np.eye(len(x))
    n, P, t0 = len(C), prefixes(C, depth), time.time()
    w = np.ones(1)
    for _ in range(depth):
        w = np.concatenate([(1 - p) * w, p * w])
    G = [None] * n
    G[depth] = unit((P * w[:, None]).T @ P)
    for i in range(depth, n - 1):
        G[i + 1] = unit((1 - p) * C[i][0].T @ G[i] @ C[i][0] + p * C[i][1].T @ G[i] @ C[i][1])
    best, pick = np.inf, G
    for t in range(steps):
        Q, pairs = np.ones((1, 1)), [None] * n
        for i in range(n - 1, depth - 1, -1):
            pairs[i] = [sym(A @ Q @ A.T) for A in C[i]]
            Q = join(*pairs[i], G[i], True)[0]
        a = np.maximum(((P @ Q) * P).sum(1), 0) / c**2
        if a.mean() < best:
            best, pick = a.mean(), list(G)
        log("metrics", t, "prefix bounds / c: mean square %.3f, largest %.3f" % (a.mean(), a.max() ** 0.5))
        if best < GOOD or time.time() - t0 > budget:
            break
        G[depth] = (1 - e) * G[depth] + e * unit((P * a[:, None]).T @ P)
        for i in range(depth, n - 1):
            G[i + 1] = (1 - e) * G[i + 1] + e * unit(join(*pairs[i], G[i], False, C[i])[1])
    return pick


# ---------------------------------------------------------------- Part B: exact data and rigorous check
def dyadic(U):
    """Round the cores to multiples of 2^-30, with first and last cores equal to unit selections."""
    H = [x.copy() for x in U]
    H[1] = np.tensordot(H[0][0], H[1], (1, 0))          # bond after site 0 now carries x_0
    H[-2] = np.tensordot(H[-2], H[-1][:, :, 0], (2, 0))  # bond before the last site now carries x_{n-1}
    H[0], H[-1] = np.eye(2)[None, :, :], np.eye(2)[:, :, None]
    for i in range(1, len(H) - 1):
        H[i] = np.rint(H[i] * 2.0**30) / 2.0**30
        if not np.isfinite(H[i]).all() or abs(H[i]).max() > 2.0**9:
            raise ArithmeticError("core out of range")
    return H


def drift(H, c):
    """Transfer matrices M[i][b] with M[0][x_0] ... M[n-1][x_{n-1}] = d(x) + c, and magnitudes A[i][b].

    State after reading x_0 .. x_i, as a row vector (A_j are the cores, u = A_0(x_0) ... A_{i-1}(x_{i-1})):
      done   finished terms of the window dynamics, as a prefix of h
      p0,p1  u if x_i = 0 (p0) or x_i = 1 (p1), zero otherwise, and zero if x_0 = 0: the flip of site i still waits
             for its right neighbour
      adv    LAM * prefix of h(1 x_0 x_1 ...)  if x_0 = 1        drop   prefix of h(x_1 x_2 ...)  if x_0 = 0
      const  the number c - 1 (x_0 = 0) or c + LAM (x_0 = 1)
    Every entry is a sum of at most two products of two exact matrices. A is the same expression with absolute
    values, so that |M - exact| <= gamma_{w+6} A entrywise, w being the inner dimension."""
    n = len(H)
    sites = [drift_site(H, c, i) for i in range(n)]
    return [s[0] for s in sites], [s[1] for s in sites]


def drift_site(H, c, i):
    """The pair (M[i], mag[i]) of drift(H, c) for one site i (the same arithmetic, computed on demand to save memory)."""
    n, X = len(H), H[i]
    if True:
        z, o = X[:, 0], X[:, 1]
        if i == 0:
            w = H[1].shape[2]
            rows = [np.concatenate([-z, np.zeros((1, 2 + w)), [[1.0, c - 1.0]]], 1),
                    np.concatenate([-LAM * o, [[0.0, 1.0]], LAM * H[1][1:2, 1], [[0.0, c + LAM]]], 1)]
            return rows, [abs(r) for r in rows]
        zp, op = H[i - 1][:, 0], H[i - 1][:, 1]
        birth, heal, birthp, healp = LAM * (o - z), z - o, LAM * (op - zp), zp - op
        pair, size = [], []
        for y in (0, 1):
            for f, acc in ((lambda t: t, pair), (abs, size)):
                Xy = f(X[:, y])
                if y == 0:
                    d0, d1 = np.zeros((len(zp), X.shape[2])), f(healp) @ f(z) + f(op) @ f(birth)
                else:
                    d0, d1 = f(birthp) @ f(o), f(healp) @ f(o)
                drop = f(H[i - 1][:, y])
                if i < n - 1:
                    left = np.concatenate([Xy, d0, d1], 0)
                    prev = np.concatenate([np.zeros((len(Xy), len(Xy))), f(zp), f(op)], 0)
                    waiting = np.zeros((len(left), 2 * len(Xy)))
                    waiting[:, y * len(Xy):(y + 1) * len(Xy)] = prev
                    blocks = [np.concatenate([left, waiting], 1), f(H[i + 1][:, y]), drop, np.ones((1, 1))]
                    T = np.zeros((sum(t.shape[0] for t in blocks), sum(t.shape[1] for t in blocks)))
                    r = k = 0
                    for t in blocks:
                        T[r:r + t.shape[0], k:k + t.shape[1]] = t
                        r, k = r + t.shape[0], k + t.shape[1]
                else:
                    # last site: the site beyond the window is always occupied; h(x_1 .. x_{n-1} 1) closes with a one
                    last = f(heal if y else birth)
                    T = np.concatenate([Xy, d0 + f(zp) @ last, d1 + f(op) @ last, np.ones((1, 1)), drop[:, 1:2],
                                        np.ones((1, 1))], 0)
                acc.append(T)
        return pair, size


class Lazy:
    """Sequence view of drift_site(H, c, i)[part]: each site's matrices are rebuilt when asked for, not stored."""

    def __init__(self, H, c, part):
        self.H, self.c, self.part = H, c, part

    def __len__(self):
        return len(self.H)

    def __getitem__(self, i):
        return drift_site(self.H, self.c, i)[self.part]


UNIT, TINY, EPS = 2.0**-53, 1e-200, 2.0**-12


def gam(k):
    """Upper bound for gamma_k = k u/(1 - k u), with 2 percent to spare for evaluating the bounds themselves."""
    return 1.02 * k * UNIT


def mirror(A):
    return np.tril(A) + np.tril(A, -1).T


def dominate(pairs, metric):
    """pairs: two pairs (Y, E), meaning a symmetric matrix known up to |X - Y| <= E entrywise.
    Returns a symmetric binary64 matrix N with N >= X in the semidefinite order for both, or raises."""
    m = len(metric)
    w = np.sqrt(np.diag(metric) / np.trace(metric) + 1e-12)
    ww = np.outer(w, w)
    # proposal (untrusted): the smallest upper bound in the metric plus a small diagonal
    N = join(pairs[0][0], pairs[1][0], metric, True)[0]
    slack = max(0.0, -min(np.linalg.eigvalsh((N - Y) * ww)[0] for Y, _ in pairs))
    rt = np.sqrt(np.maximum(np.diag(N), 0))
    pad = 4 * (np.maximum(pairs[0][1], pairs[1][1]) @ w + gam(m + 4) * rt * (rt @ w)) / w + 4 * slack / w**2 + 1e-40
    N = mirror(N + np.diag(pad))
    # proof: N - X = L L^T + F with |F - E| <= R entrywise, and every symmetric F of this kind satisfies
    # F_ii w_i > sum_{j != i} |F_ij| w_j, hence is positive semidefinite
    for Y, err in pairs:
        S = N - Y
        L = np.linalg.cholesky(S - 0.6 * np.diag(pad))
        E = S - L @ L.T
        R = err + gam(m + 2) * (abs(L) @ abs(L).T) + gam(2) * (abs(S) + abs(E)) + TINY
        off = abs(E) + R
        if not ((np.diag(E) - np.diag(R)) * w > 1.0001 * ((off - np.diag(np.diag(off))) @ w)).all():
            raise ArithmeticError("order check failed")
    return N


def congruence(A, Q, B, g):
    """A Q A^T for a matrix known up to the factor g of B >= |A|, and an entrywise error bound."""
    E = g * (B @ abs(Q) @ B.T) + TINY
    return mirror((A @ Q) @ A.T), np.maximum(E, E.T)


def bounds(M, mag, C, L, G, depth):
    """Return lists Q, v: bounds for the suffix vectors at the bonds depth .. n, and for the errors of the chain C.

    T_i(b): the exact transfer matrices, |T - M| <= gamma_{k+6} mag. t_i: their suffix vectors, t_n = 1, t_0 = d(x)+c.
    C_i(b), L_i: explicit binary64 matrices, treated as exact. c_i = L_i t_i, L_0 = L_n = 1. Then
        c_i = C_i c_{i+1} + r_i,   r_i = (L_i T_i - C_i L_{i+1}) t_{i+1}.
    Proved by induction: t_i t_i^T <= S_i (crude), and c_i c_i^T <= Q_i for i >= depth. For every row vector p and b,
        |p c_i - fl(p C_i(b)) c_{i+1}| <= |p| v_i."""
    n, one = len(M), np.ones((1, 1))
    S, Q, v = one, [None] * n + [one], [None] * n
    for i in range(n - 1, -1, -1):
        Mi, magi = M[i], mag[i]
        size = np.sqrt(np.diag(S))                        # |t_{i+1}| <= size entrywise
        k = sum(Mi[0].shape) + sum(C[i][0].shape)         # no inner product at this site is longer
        csize = abs(L[i + 1]) @ size                      # |c_{i+1}| <= csize (1 + tiny)
        v[i] = np.zeros(len(C[i][0]))
        pairs = []
        for T, B, A in zip(Mi, magi, C[i]):
            E = gam(k + 12) * (abs(L[i]) @ B + abs(A) @ abs(L[i + 1]))
            rho = 1.01 * ((abs(L[i] @ T - A @ L[i + 1]) + E) @ size) + TINY          # |r_i| <= rho entrywise
            v[i] = np.maximum(v[i], 1.01 * (rho + gam(k) * (abs(A) @ csize)) + TINY)
            if i >= depth:
                w = np.sqrt(np.diag(G[i]) / np.trace(G[i]))
                Y, E = congruence(A, Q[i + 1], abs(A), gam(2 * A.shape[1] + 2))
                # (a + r)(a + r)^T <= (1 + e) a a^T + (1 + 1/e) r r^T, and r r^T <= diag(rho_j (rho . w) / w_j)
                extra = (1 + 1 / EPS) * 1.01 * rho * (rho @ w) / w
                Y = (1 + EPS) * Y
                pairs.append((Y + np.diag(extra), (1 + 2 * EPS) * E + gam(4) * (abs(Y) + np.diag(extra))))
        if pairs:
            Q[i] = dominate(pairs, G[i])
        if i:
            W = L[i].T @ (G[i] if i >= depth else np.eye(len(L[i]))) @ L[i]
            S = dominate([congruence(T, S, B, gam(4 * k + 12)) for T, B in zip(Mi, magi)],
                         sym(W / np.trace(W)) + 1e-9 * np.eye(len(W)))
        if i % 25 == 0:
            log("site", i, "size of t %.1e" % np.sqrt(np.trace(S)), "error of one step %.1e" % v[i].max())
    return Q, v


def cover(C, Q, v, c, depth, batch=2000):
    """Prove d(x) < 0 for all words x, or raise. Words are split by prefix, depth first.

    A prefix y of length i has a row vector p and a number r >= 0 with |d(y z) + c - p c_i(z)| <= r for all suffixes z.
    It is closed when (p Q_i p^T)^(1/2) + r < c. At i = n the suffix is empty and the same test is made with Q_n = 1."""
    n, count = len(C), 0
    stack = [(0, np.ones((1, 1)), np.zeros(1))]           # disjoint sets of prefixes that together cover what is open
    while stack:
        i, P, r = stack.pop()
        r = (r + abs(P) @ v[i]) * (1 + 1e-9)
        P, r, i = np.concatenate([P @ C[i][0], P @ C[i][1]]), np.concatenate([r, r]), i + 1
        count += len(P)
        if i >= depth:
            k, aP = 2 * len(Q[i]) + 2, abs(P)
            # rounding: |fl(p Q p^T) - p Q p^T| <= gamma_k |p| |Q| |p|^T <= gamma_k (|p| s)^2 with |Q_jl| <= s_j s_l
            s = 1.01 * np.sqrt(np.diag(Q[i]))
            a = ((P @ Q[i]) * P).sum(1) + gam(k) * (aP @ s) ** 2 + TINY
            gap = c - 1.01 * r
            closed = (gap > 0) & (a < (1 - 1e-9) * gap * gap)
            if i == n and not closed.all():
                raise ArithmeticError("a word with nonnegative drift bound")
            P, r = P[~closed], r[~closed]
        for j in range(0, len(P), batch):
            stack.append((i, P[j:j + batch], r[j:j + batch]))
        if count > LIMIT:
            raise ArithmeticError("too many prefixes")
    return count


def h_at(H, X):
    t = np.ones((len(X), 1))
    for A, b in zip(H, X.T):
        t = np.where(b[:, None] == 1, t @ A[:, 1], t @ A[:, 0])
    return t[:, 0]


def direct_drift(H, x):
    """d(x) straight from its definition; a consistency test of drift(), not part of the proof."""
    n, h = len(x), lambda y: h_at(H, np.array([y]))[0]
    if x[0] == 0:
        return -1 + h(list(x[1:]) + [1]) - h(x)
    d = LAM * (1 + h([1] + list(x[:-1])) - h(x))
    for i in range(n):
        y = list(x)
        y[i] = 1 - y[i]
        rate = 1 if x[i] else LAM * ((x[i - 1] if i else 0) + (x[i + 1] if i < n - 1 else 1))
        if rate:
            d += rate * (h(y) - h(x))
    return d


def main():
    S = Solver(N, LAM)
    for chi, sweeps, tol in ((8, 2, 1e-5), (16, 2, 1e-5), (24, 2, 1e-5), (36, 1, 1e-5), (50, 1, 1e-5), (64, 1, 1e-6),
                             (CHI, 1, 1e-6)):
        S.shift = 0.1 if chi > 16 else 0.0
        for _ in range(sweeps):
            S.sweep(chi, tol, True)
        log("rank", chi, "mean drift", -S.v)
    for _ in range(3):
        S.sweep(CHI, 1e-8, False)
        log("polish, mean drift", -S.v)
    swap = lambda cores: [x.transpose(1, 0, 2) for x in cores]
    H = dyadic(swap(regauge(swap(S.U), 0.3, 0.3, 1e-12)))
    c = round(S.v * 2**20) / 2.0**20
    if not (0 < c < 1 and 0 < P < 2**13 and LAM.as_integer_ratio() == (P,4096)):
        raise ArithmeticError("dyadic range")
    del S                                                 # the search state is not needed any more (memory)
    M = Lazy(H, c, 0)                                     # transfer matrices, rebuilt site by site on demand
    rng = np.random.default_rng(0)
    X6 = (rng.random((6, N)) < 0.4).astype(int)
    t6 = [np.ones((1, 1)) for _ in X6]
    for i in range(N):
        Mi = M[i]
        t6 = [t @ Mi[x[i]] for t, x in zip(t6, X6)]
    for t, x in zip(t6, X6):
        if abs(t[0, 0] - c - direct_drift(H, list(x))) > 1e-9:
            raise ArithmeticError("transfer matrices disagree with the generator")
    C, L = coordinates(M, 0.1, 0.1, 0.01)
    log("bound dimension", max(x.shape[1] for x in C))
    G = metrics(C, c, DEPTH, STEPS, BUDGET)
    if not c > 0:
        raise ArithmeticError("c must be positive")
    Q, v = bounds(Lazy(H, c, 0), Lazy(H, c, 1), C, L, G, DEPTH)
    log("bounds checked")
    log("drift < 0 for all words; prefixes used:", cover(C, Q, v, c, DEPTH))
    print(json.dumps({"interval": [str(Fraction(P, 4096)), "1.942"]}))


if __name__ == "__main__":
    main()
