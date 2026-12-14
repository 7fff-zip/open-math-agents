# Modified by 7fff-zip from Ajaypal260 https://github.com/lefttosolve2/open-math-agents/pull/287021 (Apache-2.0). Use an eighth moment to control both raising errors.
"""Two-sided variational bounds for pyrochlore, Ajaypal260 on Left to Solve.

Adapted under Apache-2.0 from mrcoven94, PR #220834, revision
553dd2d8229cc1eefe1ff8ad818f0f2b58050df0. The geometric and spin-sector
constructions, base seeds and local ring contractions come from that work.
New pair weights, rescaled operators, dyadic Gram checks, raising bounds,
one-leg norm certificates and local graph recurrences are described in README.md.
"""

import os

for name in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[name] = "1"
import json, zlib, base64, sys, gc
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb, isqrt, lcm
from fractions import Fraction as F
import numpy as np

if not __debug__:
    raise ValueError("checks must be enabled")
np.seterr(all="ignore")
# The proposed change of basis is only a compact way of producing integer entries.


@lru_cache(None)
def bits(n, k):
    return np.array(
        sorted(sum(1 << i for i in a) for a in combinations(range(n), k)), np.int32
    )


def swap(x, i, j):
    return x ^ ((((x >> i) ^ (x >> j)) & 1) * ((1 << i) + (1 << j)))


def idx(x, p):
    return x.searchsorted(sum((x >> i & 1) << j for i, j in enumerate(p)))


def coup(n):
    B = [np.eye(1)]
    for i in range(n):
        C = []
        for k in range(i + 2):
            m = i + 1 - 2 * k
            l = []
            for j in range(abs(m), i + 2, 2):
                for z in [j - 1, j + 1]:
                    if z < 0 or z > i:
                        continue
                    U = []
                    for b in [0, 1]:
                        t = m - 1 + 2 * b
                        if abs(t) > z:
                            U.append(
                                np.zeros(
                                    (
                                        comb(i, k - b) if k >= b else 0,
                                        comb(i, (i - z) // 2)
                                        - (comb(i, (i - z) // 2 - 1) if i > z else 0),
                                    )
                                )
                            )
                        else:
                            W = B[k - b][z]
                            w = (
                                ((j + m * (1 - 2 * b)) / (2 * j)) ** 0.5
                                if z < j
                                else ((j + 2 - m * (1 - 2 * b)) / (2 * j + 4)) ** 0.5
                                * (-1) ** b
                            )
                            U.append(w * W)
                    l.append((j, np.vstack(U)))
            C.append(
                {
                    j: np.hstack([v for h, v in l if h == j])
                    for j in range(abs(m), i + 2, 2)
                }
            )
        B = C
    return B


def perm(n, sw):
    p = list(range(n))
    for i, j in sw:
        p[i], p[j] = p[j], p[i]
    return p


UNIT = 2**35
DEN = 96 * UNIT


PAIRS = [
    [-9302436, 3748250],
    [0, -257516],
    [4445036, 5334014],
    [-1736885, -26604305],
    [-20476000, -30635377],
    [32069273, -19042104],
    [32435327, -8968432],
    [0, -7297033],
    [22426071, -10042118],
    [9302436, 3748250],
    [0, -2075088],
    [-6224731, -16384108],
    [6224731, -16384108],
    [0, -14170595],
    [0, -8253688],
    [-32435327, -8968432],
    [32435327, -8968432],
    [-4445036, 5334014],
    [20476000, -30635377],
    [1736885, -26604305],
    [-32069273, -19042104],
    [-32435327, -8968432],
    [-22426071, -10042118],
    [0, -7297033],
    [-2519577, 51643385],
    [2519577, 51643385],
    [0, 15763259],
    [0, -14170595],
    [-32069273, -19042104],
    [32069273, -19042104],
    [0, 16932170],
    [-2519577, 51643385],
    [-6224731, -16384108],
    [20476000, -30635377],
    [-1736885, -26604305],
    [2519577, 51643385],
    [6224731, -16384108],
    [1736885, -26604305],
    [-20476000, -30635377],
    [0, -2075088],
    [-4445036, 5334014],
    [4445036, 5334014],
    [9302436, 3748250],
    [-9302436, 3748250],
    [0, -257516],
]


def witness():
    data = iter(np.frombuffer(zlib.decompress(base64.b64decode(DATA)), dtype="<i4"))

    def read(n, skew=False, scale=1):
        B = coup(n)
        L = {}
        for j, b in B[n // 2].items():
            d = b.shape[1]
            m = np.zeros((d, d))
            m[np.triu_indices(d)] = np.fromiter(data, float, d * (d + 1) // 2) * (
                scale / 1e8
            )
            L[j] = m - m.T if skew else m + np.triu(m, 1).T
        out = []
        for k in range(n // 2 + 1):
            A = sum(b @ L[j] @ b.T for j, b in B[k].items())
            assert np.max(abs(A)) < 2
            a = np.rint(A * UNIT).astype(np.int64)
            a = np.triu(a) + (-1 if skew else 1) * np.triu(a, 1).T
            if skew:
                np.fill_diagonal(a, 0)
            if k * 2 == n:
                a = (a + a[::-1, ::-1]) // 2
            out.append(a)
        return out + [a[::-1, ::-1] for a in out[(n - 1) // 2 :: -1]]

    l, s, o = (
        read(10, scale=1.0018083),
        read(10, scale=0.9934139),
        read(7, True, scale=1.050171),
    )
    assert next(data, None) is None
    # Spin-exchange corrections. These commute exactly with collective
    # raising. The integer coefficients in PAIRS are in units of 1/UNIT.
    # Complemented weight sectors from read() can share storage.
    l = [a.copy() for a in l]
    s = [a.copy() for a in s]
    assert len(PAIRS) == 45
    assert sum(abs(a) + abs(b) for a, b in PAIRS) < UNIT // 4
    for k in range(11):
        x = bits(10, k)
        jj = np.arange(len(x))
        for (i, j), (a, b) in zip(combinations(range(10), 2), PAIRS):
            pp = x.searchsorted(swap(x, i, j))
            l[k][jj, pp] += a
            s[k][jj, pp] += b
        assert max(np.max(abs(l[k])), np.max(abs(s[k]))) < 3 * UNIT
    for k, a in enumerate(o):
        q = np.zeros_like(a)
        for p in permutations(range(3)):
            for f in range(2):
                right = [4, 6, 5]
                r = list(range(7))
                for i, j in enumerate(p):
                    r[i], r[right[i]] = (right[j], j) if f else (j, right[j])
                j = idx(bits(7, k), r)
                q += a[np.ix_(j, j)]
        o[k] = q
    out = [[], []]
    for k in range(11):
        x = bits(10, k)
        u = idx(x, perm(10, [(0, 2), (4, 5), (8, 9)]))
        t = idx(x, perm(10, [(0, 9), (1, 7), (2, 8), (3, 6)]))

        def conj(m, j):
            return m[np.ix_(j, j)]

        def avg(m):
            return m + conj(m, t)

        transfer = 24 * avg(s[k] + conj(s[k], u))
        diff = 24 * avg(l[k] - conj(l[k], u))
        G = np.zeros_like(diff)
        for i in range(max(0, k - 3), min(k, 7) + 1):
            for y in bits(3, k - i):
                j = x.searchsorted(bits(7, i) + 128 * y)
                G[np.ix_(j, j)] = o[i]
        C = np.zeros_like(G)
        A = np.zeros_like(G)
        identity = np.eye(len(x), dtype=np.int64)
        for d, w in enumerate((1, 1, 6)):
            for i, j in combinations(range(3 * d, 3 * d + 4), 2):
                p = x.searchsorted(swap(x, i, j))
                P = identity[p]
                C += w * (G[:, p] - G[p])
                if d == 1:
                    A += (
                        (2 + (i == 3 and j == 6) - (i == 4 and j == 5))
                        * (2 * P - identity)
                        * (DEN // 8)
                    )
        out[0].append(A + transfer + diff + 2 * avg(C))
        out[1].append(-transfer)
    errors = []
    for blocks in out:
        maximum = 0
        for k, a in enumerate(blocks):
            assert np.array_equal(a, a.T) and np.array_equal(
                a, blocks[10 - k][::-1, ::-1]
            )
            assert np.max(abs(a)) < 4 * DEN
            if k:
                x = bits(10, k - 1)
                y = bits(10, k)
                R = sum((x[None, :] | (1 << i)) == y[:, None] for i in range(10))
                d = a @ R - R @ blocks[k - 1]
                assert np.max(abs(d)) <= DEN // 10**8
                # G is exact int64. Accumulate G^2 in Python integers.
                G = (d @ d.T).astype(object)
                H = G @ G
                power = sum(int(t)**2 for t in H.flat)
                maximum = max(maximum, power)
        # Tr(G^4) bounds the eighth power of the commutator norm.
        grid = 10**8
        m = maximum * grid**8
        c = isqrt(isqrt(isqrt(m))) + 1
        assert (c-1)**8 <= m < c**8
        errors.append(F(c, grid*DEN))
    return (*out, *errors)


def starperm(p):
    def u(i, j):
        return 4 + 3 * i + j - (j > i)

    q = list(p)
    for i in range(4):
        q.extend(u(p[i], p[j]) for j in range(4) if i != j)
    return q


def orders(n):
    if n == 18:
        return [[(3 * i + k) % 18 for k in range(18)] for i in range(6)]
    out = []
    for a, b in combinations(range(4), 2):
        c, d = [i for i in range(4) if i not in (a, b)]

        def u(i, j):
            return 4 + 3 * i + j - (j > i)

        p = [u(a, c), u(a, b), u(a, d), a, c, d, b, u(b, a), u(b, d), u(b, c)]
        out.append(p + [i for i in range(n) if i not in p])
    return out


def sectors(n, x):
    group = []
    for i, f, h in product(range(6 if n == 18 else 2), range(2), range(2)):
        if n == 18:
            p = [
                3 * ((i + (-1) ** f * (j // 3) + (j % 3 == 0) * f) % 6) + j % 3
                for j in range(18)
            ]
        else:
            p = starperm([j ^ i ^ (f * 2) for j in range(4)])
        y = idx(x, p)
        group.append((i, f, h, len(y) - 1 - y if h else y))
    D = len(group)
    G = np.array([y for i, f, h, y in group])
    roots = np.flatnonzero(G.min(0) == np.arange(len(x)))
    # project representatives and select independent columns in each orbit
    for mode in range(2 if n == 18 else 1):
        for r, t, v in product([1, -1], repeat=3):
            if mode and t == -1:
                continue
            weights = np.array(
                [
                    r**i * t**f * v**h * ([2, -1, -1][i % 3] if mode else 1)
                    for i, f, h, y in group
                ]
            )
            diag = ((G == np.arange(len(x))) * weights[:, None]).sum(0)
            ix = []
            offset = np.zeros(len(x), int)
            for a in roots:
                b = G[:, a]
                b = b[diag[b] > 0]
                if not len(b):
                    continue
                i = b[0]
                ix.append(i)
                if mode:
                    for j in b:
                        if diag[i] * diag[j] > (weights[G[:, i] == j].sum()) ** 2:
                            offset[j] = 1
                            ix.append(j)
                            break
            assert sum(diag) == D * len(ix)
            ix = np.array(ix)
            cols = np.zeros((1 + mode, len(x)), np.int32)
            val = np.zeros_like(cols)
            for g, w in zip(G, weights):
                key = (offset[ix], g[ix])
                cols[key] = np.arange(len(ix))
                val[key] += w
            yield ix, cols, val


def positive(A):
    """Check a two-part dyadic Cholesky witness by exact residual dominance."""
    n = len(A)
    assert np.array_equal(A, A.T) and n <= 4096
    d = np.diag_indices(n)
    assert np.all(A[d] > 0)
    scales = np.array([2.0 ** ((51 - int(x).bit_length()) // 2) for x in A[d]])
    assert np.min(scales) >= 1
    A *= scales[:, None]
    A *= scales
    assert np.max(abs(A)) < 2**52
    original = A[d].copy()
    A[d] *= 1 - 2.0e-9
    L = np.linalg.cholesky(A)
    A[d] = original
    S = 2**20
    U = np.rint(L)
    V = np.rint((L - U) * S)
    del L
    for T in (U, V):
        assert np.max(abs(T)) < 2**26
        assert np.max((T * T).sum(1)) < 2**52
    for i in range(0, n, 192):
        j = min(i + 192, n)
        G = (A[i:j] - U[i:j] @ U.T).astype(np.int64)
        assert np.max(abs(G)) < 2**39
        R = G * S
        R -= (U[i:j] @ V.T).astype(np.int64)
        R -= (V[i:j] @ U.T).astype(np.int64)
        R -= (V[i:j] @ V.T).astype(np.int64) // S
        assert np.max(abs(R)) < 2**50
        # R rounds S times the residual upwards by <1 per entry.
        assert np.all(np.abs(R).sum(1) + n < 2 * R[np.arange(j - i), np.arange(i, j)])


def prove(n, local, add):
    x = bits(n, n // 2)
    lookup = np.zeros(1 << n, np.int32)
    lookup[x] = np.arange(len(x))
    maps = []
    for p in orders(n):
        y = sum((x >> j & 1) << i for i, j in enumerate(p))
        low = y % 1024
        a = np.arange(1024)
        repl = sum((a >> i & 1) << j for i, j in enumerate(p[:10]))
        maps.append((x ^ repl[low], low, repl))
    counts = np.array([i.bit_count() for i in range(1024)])
    for ix, cols, vals in sectors(n, x):
        m = len(ix)
        A = np.zeros((m, m))
        for rest, low, repl in maps:
            k = counts[low[ix]]
            for i in range(1, 10):
                s = np.flatnonzero(k == i)
                if not len(s):
                    continue
                b = bits(10, i)
                y = lookup[rest[ix[s], None] + repl[b]]
                W = local[i][b.searchsorted(low[ix[s]])].astype(float)
                for col, val in zip(cols, vals):
                    for j in range(0, len(s), 192):
                        w = slice(j, j + 192)
                        C = col[y[w]] + m * np.arange(len(s[w]))[:, None]
                        A[s[w]] += np.bincount(
                            C.ravel(),
                            (W[w] * val[y[w]]).ravel(),
                            minlength=m * len(s[w]),
                        ).reshape(-1, m)
        for col, val in zip(cols, vals):
            A[np.arange(m), col[ix]] += val[ix].astype(float) * (6 * add)

        positive(A)
        del A


def lower():
    a, b, ea, eb = witness()
    # Round these shifts *down* to multiples of 1/DEN.
    sd = 3281849749
    sc = 7329834919
    P = 10**10
    prove(16, b, DEN * sd // P)
    prove(18, a, DEN * sc // P)

    def ladder(n):
        return sum(F(10**8, isqrt((n - 2 * k) * 10**16)) for k in range(n // 2))

    return -(F(sd + sc, P) + ladder(16) * eb + ladder(18) * ea) / 2


def subsets(p):
    return [s for k in range(len(p) + 1) for s in combinations(p, k)]


def atom():
    cf = [(0,) * 6]
    for k in (1, 2):
        for I in combinations(range(6), k):
            for p in product(range(1, 5), repeat=k):
                q = [0] * 6
                for i, j in zip(I, p):
                    q[i] = j
                cf.append(tuple(q))
    y = (
        np.frombuffer(zlib.decompress(base64.b64decode(RING)), dtype="<i4")
        .reshape(len(cf), 64)
        .astype(np.int64)
    )
    assert abs(y).max() <= 2**22
    norm = int((y * y).sum())
    assert norm <= 2**45
    x = np.arange(64)
    for p in [[(i + 1) % 6 for i in range(6)], [(1 - i) % 6 for i in range(6)]]:
        r = idx(x, p)
        if p[1] == 0:
            p = [(-i) % 6 for i in range(6)]
        order = [cf.index(tuple(q[p.index(j)] for j in range(6))) for q in cf]
        assert np.array_equal(y, -y[order][:, r])
    m, a, b = PARAMS
    d = m * m + 3 * a * a + b * b
    v = [m * m - 3 * a * a - b * b, 2 * m * a, 2 * m * a, 2 * m * a, 2 * m * b]
    assert sum(i * i for i in v) == d * d and min(v) > 0
    q = lcm(*v)
    t = [d * (q // i) for i in v]
    identity = np.eye(64, dtype=int)
    z = np.diag((x & 1) + (x >> 1 & 1) - 1)
    up = sum(identity[x ^ (1 << i)] * (x >> i & 1)[:, None] for i in [0, 1])
    ring = sum(2 * identity[swap(x, i, (i + 1) % 6)] - identity for i in range(6))
    return y, np.array(cf), norm, t, q, [z, up, up.T, identity, ring]


def gram(S, y, cf, t, q, ops):
    # A leg numbered zero stays open. Other legs in S carry full edge weights.
    I, ix = np.unique(cf[:, (0,) + S], axis=0, return_inverse=True)
    _, kx = np.unique(np.delete(cf, (0,) + S, axis=1), axis=0, return_inverse=True)
    P = np.zeros((len(I), max(kx) + 1, 64))
    P[ix, kx] = y
    B = P.reshape(len(I), -1)
    raw = np.array([(P @ o).reshape(B.shape) @ B.T for o in ops], dtype=np.int64)
    ext, ex = np.unique(I[:, 1:], axis=0, return_inverse=True)
    # virtual label zero on each side is always present
    A = np.zeros((5, 5, 5, len(ext), len(ext)), np.int64)
    A[:, I[:, 0, None], I[:, 0], ex[:, None], ex] = raw
    A = A.reshape(125, -1)
    tw = np.prod(np.array(t, dtype=object)[ext], axis=1)
    w = (tw[:, None] * tw).ravel()
    G = np.zeros((125, 125), object)
    groups = np.count_nonzero(ext, axis=1)
    for i, j in product(range(3), repeat=2):
        mask = ((groups[:, None] == i) & (groups == j)).ravel()
        if not np.any(mask):
            continue
        block = A[:, mask]
        rows = np.flatnonzero(np.any(block, axis=1))
        X = block[rows].astype(object)
        G[np.ix_(rows, rows)] += (X * w[mask]) @ X.T
    return G * q ** (10 - 2 * len(S))


def sqrt_upper(x, y, scale=10**7):
    assert x >= 0 and y > 0
    return isqrt(int(x) * scale**2 // int(y)) + 1


def opnorm(R, G, den):
    """An exact 24 by 24 positive-definite check for the one-leg bound."""
    # R has a one-dimensional nullspace with nonzero coordinate 0.
    # Both R and M annihilate that vector. A principal compression
    # onto coordinates 1: therefore suffices.
    M = (R @ G @ R)[1:, 1:]
    H = R[1:, 1:]
    assert np.array_equal(H, H.T) and np.array_equal(M, M.T)

    def scaled(x, unit):
        # The entries can have several hundred digits.
        return np.array([[int(v) / unit for v in row] for row in x])

    h = max(abs(int(v)) for v in H.flat)
    L = np.linalg.cholesky(scaled(H, h))
    V = np.linalg.inv(L)
    x = np.linalg.eigvalsh(V @ scaled(M, h * den) @ V.T)[-1]
    r = int(np.sqrt(max(x, 0.0)) * W) + 1
    for _ in range(16):
        C = r * r * den * H - W**2 * M
        a = max(abs(int(v)) for v in C.flat)
        if a:
            B = scaled(C, a)
            lamb = np.linalg.eigvalsh(B)[0]
            if lamb > 1.0e-13:
                S = 1 << 49
                Y = np.linalg.cholesky(B - 0.5 * lamb * np.eye(len(B)))
                assert np.isfinite(Y).all() and np.max(abs(Y)) < 2
                D = np.rint(S * Y).astype(np.int64).astype(object)
                E = S * S * C - a * (D @ D.T)
                if np.all(2 * np.diag(E) > np.abs(E).sum(1)):
                    return r
        r += 1
    raise ArithmeticError("one-leg bound failed")


def tensors():
    y, cf, norm, t, q, ops = atom()
    U = subsets(range(1, 6))
    den = norm**2 * q**10
    gs = {}
    for S in U:
        rev = tuple(sorted(6 - i for i in S))
        if rev < S:
            gs[S] = gs[rev]
            continue
        gs[S] = gram(S, y, cf, t, q, ops) - sum(gs[j] for j in subsets(S)[:-1])
    diag = np.eye(5, dtype=object).ravel()
    tw = np.outer(np.array(t, object), t).ravel()
    residual = np.diag(tw) - q * q * np.outer(diag, diag)
    f = {}
    w = {}
    for S, A in gs.items():
        M = residual @ A[75:100, 75:100]
        size = sqrt_upper(np.trace(M), den * q * q)
        w[S] = (
            min(size, opnorm(residual, A[75:100, 75:100], den * q * q)) if S else size
        )
        for i in range(6):
            P = tuple(sorted((j + i) % 6 for j in (0,) + S))
            assert f.setdefault(P, size) == size
    # 24 times the two-ring observable, centered at twice the proposed reference.
    ref = -488522
    K = np.zeros((5, 5), object)
    K[0, 0] = 24
    K[1, 2] = K[2, 1] = 12
    K[4, 3] = K[3, 4] = 1
    K *= 10**6
    K[3, 3] = -48 * ref
    J = np.eye(5, dtype=object)[[0, 3, 2, 1, 4]] * np.array([1, 1, -1, 1, 1], object)
    C = np.kron(K, np.kron(J, J) * tw)

    # Gram contraction for the marked edge, with the two external subsets fixed.
    def contracted(C):
        out = {}
        for S, A in gs.items():
            B = np.zeros_like(A)
            i, j = np.nonzero(C)
            for u, v in zip(i, j):
                B[u] += C[u, v] * A[v]
            R = np.zeros_like(A)
            for u, v in zip(i, j):
                R[:, u] += C[u, v] * B[:, v]
            ix = np.flatnonzero(R)
            for T, G in gs.items():
                if T >= S:
                    value = R.ravel()[ix] @ G.ravel()[ix]
                    out[S, T] = out[T, S] = value
        return out

    val = contracted(C)
    cost = {
        st: sqrt_upper(x, (24 * 10**6 * q * q * den) ** 2, 10**8)
        for st, x in val.items()
    }
    return w, f, cost, ref


# Integer scales for local norms, boundary tensors, and deletion ratios
W = 10**7
BND = 10**11
RBASE = 10**6
RATIO = 1000356
DEEP = 4
LIMIT = 3
EXTRA = True


def up(x, y):
    return (x + y - 1) // y


def boundary(w, f):
    N = 18

    def cap(s):
        return min(5 * s // 2, s * s // 4)

    def arity(i, S):
        return w[tuple(sorted((j - i) % 6 for j in S))]

    def canonical(S):
        return min(
            tuple(sorted((g * (i - a)) % 6 for i in S)) for g in (1, -1) for a in S
        )

    def weights(I, S):
        if len(I) == 1:
            return arity(I[0], S)
        if len(S) == 1:
            return arity(S[0], I)
        return f[tuple(sorted(I + S))]

    patterns = {}
    for I in subsets(range(6))[1:]:
        if I != canonical(I):
            continue
        k = len(I)
        p = tuple(i for i in range(6) if i not in I)
        sizes = [(S, weights(I, S)) for S in subsets(p)]
        assert RATIO * sum(
            v * 56 ** len(S) * 100 ** (6 - len(S)) for S, v in sizes
        ) <= RBASE * W * 56**k * 100 ** (6 - k)
        for labels in product(range(3), repeat=len(p)):
            u, v = labels.count(1), labels.count(2)
            z = np.zeros((1 + u, 1 + v, 7 - k - u - v), int)
            for S, a in sizes:
                l = [labels[p.index(i)] for i in S]
                z[l.count(1), l.count(2), l.count(0)] += a
            patterns.setdefault((k, u, v), set()).add(tuple(z.ravel()))
    for key, rows in patterns.items():
        k, u, v = key
        a = np.array(sorted(rows))
        keep = ~np.any(
            (a[:, None] >= a[None, :]).all(-1) & ~np.eye(len(a), dtype=bool), axis=0
        )
        patterns[key] = (
            list(product(range(u + 1), range(v + 1), range(7 - k - u - v))),
            a[keep],
        )
    states = [
        (s, d, e)
        for d in range(N + 1)
        if d != 1
        for s in range(N + 1 - d)
        for e in range(cap(s) + 1)
    ]
    ids = {t: i for i, t in enumerate(states)}
    # Table entries are for at most e adjacencies.
    rules = {}
    for i, (s, d, e) in enumerate(states):
        for k in ([1] if s else []) + list(range(2, min(6, d) + 1)):
            D = d - (k if k > 1 else 0)
            t = s - int(k == 1)
            if D == 1:
                continue
            for u in range(1 + min(t, 6 - k, 2 * e // s if k == 1 else t)):
                for v in range(1 + min(6 - k - u, D // 2)):
                    keys, a = patterns[k, u, v]
                    dest = []
                    for j, h, l in keys:
                        E = min(cap(t - j), e - (u if k == 1 else 0)) + min(2, l) * (
                            t - u
                        )
                        x = t - j + l
                        y = D + 2 * j + h
                        dest.append(
                            ids.get((x, y, min(E, cap(x))), len(states) + x + y)
                        )
                    rules.setdefault(len(keys), []).append(
                        (2 * i + int(k != 1), dest, a)
                    )
    mats = []
    for group in rules.values():
        mat = np.vstack([a for i, d, a in group])
        assert mat.max() <= W and mat.sum(1).max() <= 2 * W
        mats.append(
            (
                np.array([i for i, d, a in group for _ in a]),
                np.array([d for i, d, a in group for _ in a]),
                mat,
            )
        )
    tab = np.array(
        [up(BND * 56 ** (s + d), 100 ** (s + d)) for s, d, e in states]
        + [up(BND * 56**i, 100**i) for i in range(N + 6)]
    )
    for _ in range(52):
        r = np.zeros(2 * len(states), np.int64)
        for i, d, a in mats:
            np.maximum.at(r, i, (a * tab[d]).sum(1))
        r = up(up(r, W) * RATIO, RBASE)
        r[r == 0] = BND
        tab[: len(states)] = np.minimum(tab[: len(states)], r.reshape(-1, 2).min(1))
    return dict(zip(states, map(int, tab)))


# The ring graph as a periodic voltage graph in four diamond coordinates.
def graph():
    labels = [(0, 0), (1, 1), (3, 9), (2, 5), (2, 11), (1, 4), (3, 6), (0, 6)]

    def tag(x):
        return 6 * (x[3] % 2) + (x[1] + 3 * x[2] + x[3]) % 6

    def cycle(k):
        c = []
        a = [0] * 4
        dirs = list(combinations(range(4), 3))[k] * 2
        for i, d in enumerate(dirs):
            c.append(tuple(a))
            a[d] += (-1) ** i
        assert not any(a)
        return c, dirs

    sites = []
    inc = {}
    for i, (k, l) in enumerate(labels):
        c, dirs = cycle(k)
        for j, p in enumerate(c):
            s = ((l // 6 + tag(p) // 6) % 2) * 6 + (l + tag(p)) % 6
            inc.setdefault((s, j % 2), []).append((i, j, p))
            if j % 2 == 0:
                sites.extend([(s, dirs[j]), (s, dirs[j - 1])])
    assert len(set(sites)) == len(sites) == 48 and len(inc) == 24
    adj = [[None] * 6 for _ in labels]
    for pair in inc.values():
        assert len(pair) == 2
        for (i, j, p), (k, l, q) in permutations(pair):
            adj[i][j] = k, l, tuple(a - b for a, b in zip(p, q))

    @lru_cache(None)
    def neighbors(v):
        i, x = v
        return {
            (k, tuple(a + b for a, b in zip(x, y))): (j, l)
            for j, (k, l, y) in enumerate(adj[i])
        }

    roots = [(i, (0,) * 4) for i in range(8)]
    for a in roots:
        n = neighbors(a)
        assert len(n) == 6 and a not in n
        for b in n:
            assert not (n.keys() & neighbors(b).keys())
            for c in neighbors(b):
                if a != c:
                    assert len(n.keys() & neighbors(c).keys()) <= 2
    return roots, neighbors, adj


SYMMETRIES = [
    [
        [0, 1, 2, 3],
        -1,
        [
            [7, 3, 1, [0, 0, 0, 0]],
            [1, 3, 1, [0, 0, 1, -1]],
            [6, 3, 1, [1, -2, 2, -1]],
            [3, 3, 1, [0, -1, 2, -1]],
            [4, 3, 1, [0, -1, 2, -1]],
            [5, 3, 1, [0, 0, 1, -1]],
            [2, 3, 1, [1, -2, 2, -1]],
            [0, 3, 1, [0, 0, 0, 0]],
        ],
    ],
    [
        [3, 2, 1, 0],
        1,
        [
            [2, 0, -1, [0, 0, 0, 0]],
            [3, 0, -1, [0, 0, 0, 0]],
            [0, 0, -1, [0, 0, 0, 0]],
            [1, 0, -1, [0, 0, 0, 0]],
            [5, 0, -1, [0, 0, 0, 0]],
            [4, 0, -1, [0, 0, 0, 0]],
            [7, 0, -1, [0, 0, 0, 0]],
            [6, 0, -1, [0, 0, 0, 0]],
        ],
    ],
    [
        [3, 2, 1, 0],
        -1,
        [
            [6, 3, -1, [0, 0, 0, 0]],
            [3, 3, -1, [-1, 1, 0, 0]],
            [7, 3, -1, [-1, 2, -2, 1]],
            [1, 3, -1, [-1, 2, -1, 0]],
            [5, 3, -1, [-1, 2, -1, 0]],
            [4, 3, -1, [-1, 1, 0, 0]],
            [0, 3, -1, [-1, 2, -2, 1]],
            [2, 3, -1, [0, 0, 0, 0]],
        ],
    ],
]


def edge_orbits(adj, w, cost):
    """Check explicit affine isomorphisms before reusing any edge estimate."""
    rev = lambda S: tuple(sorted(6 - x for x in S))
    assert all(w[S] == w[rev(S)] for S in w)
    assert all(cost[S, T] == cost[rev(S), T] == cost[T, S] for S, T in cost)
    keys = set(product(range(8), range(6)))
    link = {k: {k} for k in keys}
    for i, j in keys:
        link[i, j].add(adj[i][j][:2])
    for perm, sign, spec in SYMMETRIES:
        assert sorted(perm) == list(range(4)) and sign in (-1, 1)
        assert sorted(z[0] for z in spec) == list(range(8))
        for i, j in keys:
            r, h, d, delta = spec[i]
            assert d in (-1, 1)
            R = (h + d * j) % 6
            k, l, v = adj[i][j]
            z, g, f, t = spec[k]
            y = tuple(sign * v[perm[a]] + t[a] - delta[a] for a in range(4))
            assert adj[r][R] == (z, (g + f * l) % 6, y)
            link[i, j].add((r, R))
    seen = set()
    for edge in sorted(keys):
        if edge in seen:
            continue
        group = {edge}
        while True:
            grown = group.union(*(link[u] for u in group))
            if group == grown:
                break
            group = grown
        assert not seen.intersection(group)
        seen.update(group)
        yield len(group), edge
    assert seen == keys


def estimate(w, f, cost):
    tab = boundary(w, f)
    roots, nei, adj = graph()

    def grow(vals):
        return up(sum(w[S] * x for S, x in vals) * RATIO, RBASE * W)

    # Two isolated incoming legs with up to m common available neighbors.
    pair = [tab[2, 0, 0]] * 3
    for _ in range(20):
        pair = [
            min(
                pair[m],
                max(
                    grow(
                        (
                            S,
                            (
                                tab[1, 0, 0]
                                if not S
                                else (tab[2, 0, 1] if S[0] in C else pair[2])
                                if len(S) == 1
                                else tab[1 + len(S), 0, len(set(S) & set(C))]
                            ),
                        )
                        for S in w
                    )
                    for C in combinations(range(1, 6), m)
                ),
            )
            for m in range(3)
        ]
    single = tab[1, 0, 0]
    for _ in range(20):
        single = min(
            single,
            grow(
                (
                    S,
                    (
                        pair[1]
                        if len(S) == 2
                        else single
                        if len(S) == 1
                        else tab[len(S), 0, 0]
                    ),
                )
                for S in w
            ),
        )

    # For an actual set of singly decorated vertices, record exactly how
    # each direction from a candidate removal changes the adjacency count.
    @lru_cache(None)
    def signature(size, remaining_edges, marks):
        total = 0
        for S, weight in w.items():
            e = remaining_edges
            j = 0
            for r in S:
                t = marks[r - 1]
                if t < 0:
                    break
                if t >= 10:
                    e -= t - 10
                    j += 1
                else:
                    e += t
            else:
                s = size - 1 + len(S) - 2 * j
                if j:
                    value = tab[s, 2 * j, e]
                elif not s:
                    value = BND
                elif s == 1:
                    value = single
                elif s == 2 and not e:
                    value = pair[2]
                else:
                    value = tab[s, 0, e]
                total += weight * value
        return up(total * RATIO, RBASE * W)

    # Intern each vertex of the local patch and use bit sets for holes
    # and adjacency. A port is 6*index plus its cyclic label at the vertex.
    vertices = []

    @lru_cache(None)
    def number(x):
        vertices.append(x)
        return len(vertices) - 1

    @lru_cache(None)
    def mask(x):
        return sum(1 << number(y) for y in nei(vertices[x]))

    @lru_cache(None)
    def ports(p):
        x, i = divmod(p, 6)
        data = [None] * 6
        for y, (r, j) in nei(vertices[x]).items():
            t = number(y)
            data[(r - i) % 6] = (6 * t + j, 1 << t, mask(t))
        return data

    @lru_cache(65000)
    def evaluate(items, holes, depth):
        size = len(items)
        if not size:
            return BND
        active = sum(1 << (p // 6) for p in items)
        assert active.bit_count() == size and not active & holes
        adjacencies = [mask(p // 6) for p in items]
        deg = [(a & active).bit_count() for a in adjacencies]
        e = sum(deg) // 2
        if size == 1:
            ans = single
        elif size == 2 and not e:
            a, b = adjacencies
            ans = pair[(a & b & ~holes).bit_count()]
        else:
            ans = tab[size, 0, e]
        if not depth or size > 12:
            return ans
        for k, p in enumerate(items):
            P = ports(p)
            assert P[0][1] & holes
            remain = e - deg[k]
            marks = tuple(
                -1
                if bit & holes
                else 9 + (nb & active).bit_count()
                if bit & active
                else (nb & active).bit_count() - 1
                for y, bit, nb in P[1:]
            )
            ans = min(ans, signature(size, remain, marks))
            if depth == 1 or size > DEEP or (depth > 2 and size > LIMIT):
                continue
            removed = holes | (1 << (p // 6))
            others = items[:k] + items[k + 1 :]
            total = 0
            for S, a in w.items():
                n = 0
                e1 = remain
                fresh = []
                for r in S:
                    t = marks[r - 1]
                    if t < 0:
                        break
                    if t >= 10:
                        e1 -= t - 10
                        n += 2
                    else:
                        e1 += t
                        fresh.append(P[r][0])
                else:
                    if n:
                        bound = tab[size - 1 + len(S) - n, n, e1]
                    else:
                        u = tuple(sorted(others + tuple(fresh)))
                        bound = evaluate(
                            u, removed, min(depth - 1, 3 if len(u) <= 2 else 2)
                        )
                    total += a * bound
            ans = min(ans, up(total * RATIO, RBASE * W))
        return ans

    def frame(x, i):
        return {(r - i) % 6: 6 * number(y) + h for y, (r, h) in nei(x).items()}

    def closure(a, b):
        i, j = nei(a)[b]
        A, B = frame(a, i), frame(b, j)
        holes = (1 << number(a)) | (1 << number(b))
        return sum(
            v
            * evaluate(
                tuple(sorted([A[i] for i in S] + [B[i] for i in T])),
                holes,
                (
                    4
                    if len(S) + len(T) <= 1 and EXTRA
                    else (3 if len(S) + len(T) <= LIMIT else 2)
                ),
            )
            for (S, T), v in cost.items()
        )

    def deletion(a):
        A = frame(a, 0)
        holes = 1 << number(a)
        return sum(
            v * evaluate(tuple(sorted(A[i] for i in S)), holes, 2 if len(S) <= 4 else 1)
            for S, v in f.items()
        )

    cond = max(map(deletion, roots))
    print(
        "deletion test slack",
        (RATIO - RBASE) * W * BND - cond * RATIO,
        file=sys.stderr,
        flush=True,
    )
    assert cond * RATIO <= (RATIO - RBASE) * W * BND
    vals = []
    for mult, (i, j) in edge_orbits(adj, w, cost):
        a = roots[i]
        (b,) = [b for b, (p, q) in nei(a).items() if p == j]
        vals.append(mult * closure(a, b))

    return F(sum(vals) * RATIO**2, 48 * 10**8 * BND * RBASE**2 * 2)


def verify():
    lo = lower()
    print("lower", float(lo), lo, file=sys.stderr, flush=True)
    gc.collect()
    w, f, cost, ref = tensors()
    hi = F(ref, 10**6) + estimate(w, f, cost)
    print("upper", float(hi), hi, file=sys.stderr, flush=True)
    assert F("-0.5305842363204") <= lo <= hi <= F("-0.488366596190")
    print(json.dumps({"interval": ["-0.5305842363204", "-0.488366596190"]}))


# Upper triangles of coefficient matrices for two 10-site operators and one
# 7-site generator. Base64 of zlib-compressed little-endian signed int32.
DATA = (
    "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"
    "MW/TUi+4fpTg6VYdgzKd8VP45wSrkc9rkB/aHmSi8OxpHRxRM8gFV0M1+NatOZpILcw8qeesyWZW+OmA3ecB5aJkhsaQslIKnHS3"
    "skWPfMq6VULjSiIb3M5n5AU3uHw7R4+jFvacosSFV1osPEpm+NWDx0Id80aLbPNODkikOGCvxTL/6vi5TIEX1zRYAz3z3KXYOa6Q"
    "w/xMlJ3/bvVU5P7dm887krhA9Lxb5VheTDIxzK+Qu1JN3NmpCixSBUr2psl+d4SeNdHvaCnMniTD5MdaLK1lg14+Ujg3yPu7N52v"
    "bGOHquSeG25YsdRMg5MEL+d/Z8ZDPZUfqqJpbQecqmaDN9csfL9HjQG1Urm3wEr3wl0MGG5lZBklHq3R8ZvIVm3XN0TGYpHhBYN2"
    "jVUg/2shM0KsvKFMoeNNE30PuWLuFAvP/9FA374UGh0mz8x0xqm5Rp7KO0/Ds3x+OV7Mq7+yOddBsItjdcR/s8Fr4RtLb2rwbJjq"
    "7970X1kHFnHeo+PF5+5rYbgqcmu0FIfd+2BepAPKpQgtSU1liyU2cFKfpDwgjy4GGxSPesSa5TbT87wGwUEi3zYWdeAPePvao/9N"
    "8uF2wJMa+DsHo8phDX5PN3L4l0KaWvzmQf8MHs8AzuhMPCQ8++stDXavdcBNnZ41OggeCLPHgcPDcH4EkFyaXC8ywU6xV3+MgjHL"
    "kZbrctQYIkXmHkccHmWPHsk6un6VYYeLFIOTzew5SA5FNUek/xbs193IataSZwd1RajQgM09gajxRX/H6nj5D7ttN/HbRAuXZEr+"
    "jpV2S4sBD4qZIHK/Z4SVX36IOvPUwDJVhTtfDKx7ifyc9kbyYUQ+5zbZz41ePpg608KN+yKYleEO34N6vq3pgB91wrl0uj2SXD/z"
    "1x8z2/Ux8NimFK5vpoWXONeXIRp4NbzAjJkin0WRAwMA2/4SVEtcyt1r1fj1No+3fitgqmClzbhYtrtO9v5s4INzei7dEsXWYyWI"
    "uSv0dZ0tjnoq8Ge9I17fk+CBnehxoTnlQ60cHKjAp+jdrDzfTJfO8bwn9Kp/mvCof1Qo00SLevUtrFa9mM/t3zDxvIVPPIC5DZVo"
    "UZM0NrPDwB7kdJFVtujUCN8C9D8p5K6lBzplW3nysYk5m8R9fwH6w4V842qhTY2HkoDZvvBcep9Zm1RYss8VEyfFMl/0TUFg8d/9"
    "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"
    "9X8AgilUyg=="
)

# Ring amplitudes (same encoding) and stereographic coordinates.
RING = (
    "eNrlXQ2MZlV5/nbdmcEFxVVEflypQYwFkbXZusDKCglqtNW6IbbFyromdNllSNqIP8GWiqVq6s9GEwZYJOmytEBsDERbDUIisrKs"
    "ddOCyta6GOVnVSC4Ulh0ZmG+3mfmPDvP9857/ub77swmfZPJfN937z333Hve8573nPd5n9PpxGXvqc919ftHvnzE1P/PXfh09/gf"
    "vGDW+fgd/4dfuPzgZ/7Oa22ZKixTz+d9J559uKt1sPXUunll1siffrzb/e3V3YPlfOHqRZ0nL1s09Xn5vslZ9X/Zpye7l26a/v3q"
    "7qLq+71wU6fzlU/5xy7uTHZT1z7ykvr7lcr3bun9/kcPPJ+sy7+fvNj9/e4nut01R01/XvVn3WgZPIZzcU3NPWJ1tM8wSMm9+1jb"
    "oa3R5rVC3YKuQefsceomdBU6S4EuQ6dr73fuqb3fX/Te6TJe/ppO58vnzz7/6a+E8ya73Tt/f+Z+193W7W74E79MlTt/MH2Nnj91"
    "ze6m7EW9dVD5y5u63Sf2TP/OOtgyS4R93ntX7J9eu6Fd2P9tu5T0T7Qb7Yu2W0n/b1Ns32GfRP9M9WPbT3N2I9ePc30edaF9sXaj"
    "zf6fE9t2bFu0tTeO5OwLdQu65o0z1E1vLKFO67hW2//ZJ9E/vX7FPo/+r/0Qn9k/0Vdj96NNgX3Rfo7P7P+wBV49tW5z7f9833jP"
    "2s/xvmPjsx3zre0ofd/UFdv/aRdStmO+9Rr90ev/2mfZH63tSPVHHrN9WMvybAnqkrMRbUju3du2Y9uW2nSrO6pbKT8TusrxiHaB"
    "tqPGX7R9VcdYr1/p+K/9EHahdvzXfo5rU+M/ylTfxLMptX6Wti3eJdvS6894t2zbufhZaJOUr5ibO7Qlto/bPu35+TF7wX5b0v9x"
    "bmoukaqDrWPOT+lHcu8+Naeby7yNugVd8/x/6iZ0Vfs/dHku89LY+I/+7PUr9nn0f+2HsAvsnyX9X8+n3WH/13mB2inai37Gf/Z5"
    "712xf3rthnZh/7ftUtI/0W60L9puJf2/TbF9h30S/TPnV2s/zdmNXD/O9XnUhfbF2o02+39ObNuxbdHWJX6h1R3qFnTNG2eom95Y"
    "Qp2u8Rdj8//Y+M8+b8d/Hc9L/H/1F+z4Tx8kNv73M//n+8Z71n6O953y2VJ+Wen7pq7Y/p/z/2vmc4MS9Eev/6f8dPbLkvU/24dT"
    "8wr2/5yNaENy7962Hdu21KZb3UnNM+1YpfNI6DJtR42/aPuqjrFev9LxX/uhzudLx3/t5zr/98Z/nf/rumOp/3/cU838cf/0dfis"
    "x/51Wfrau5b0p0O58udTLuhOP/s/Lm109aUzv598Yqdzxvj0sZ88O7vd7/95t/tsaJ+/eG3vsbf+PN8vV4x0Ol8M1z/0k97z//7p"
    "9PUPHdni+udw7/exx6frsuHRbvf9z8+u16uPnv6/v3lXH/3vmeOjL2/6xvHTn/85sUyxMbzjZw/vdN69dOb3nz3W7R4e6vLZ182+"
    "7trm2NJnpq/92v7eeq0aL7eLY+H/3kanJ0SvG7PVPWskvO9nZpc39Ntu98xgf4824bnbjsjf99ihTmc8lH+Kqf/O36Xrf2DJ4Nqb"
    "Og/9Z1+gTlI/V4zMvg46T/2/3+h7iX6iT7F/oa/V6H9J/5qrvH5vb9m7wjPe3fzf45z/3OT0+Z9qnoWfISubz2vC95O68fqyTJS/"
    "S4bOJc3nvxme+WwFZbL8lZO95f/ouPbswx0npI//ndH93Q9O1+3e5lle+8J8+Sf8pvdZTgv3W9o847/8z+z3eF/oK3/dHD/hpJnf"
    "b2z+Phb61ReeLNeX603fu/bA9PfPNP31TKcdbwi+2fkT3e5WsXOfbOqzJXw+/9n4/XlsS7iGv6MslKn3UEFdUCetY+wZ+rH/tMmw"
    "zxsdu0qbD/vPsYA2mfb52uH4/TimYHzhWEObT/uPscBehzGF4wvGmrna/1qx+pnTf+ok9PO+gnax/Ys6D/0/zel77FPoX+xr1Hnq"
    "/42HjrvVee+v+2ubsw+kr7fl/+LFYT61dOZzP5Ibe+3YzbEdY/2xQ/nyre9A3wK+BnyOWb5g6GPwVTaJ/YAvs3dJr4/jCX0enDtm"
    "6k3/xKs36kX/x9arxD9BvelfbZqs839K/Ku5irWdtMlbInacNh+2Wu00bDLt85mJ8Z/HcK7acZRF+791sT9ubDF1HIT9r9XPnP6z"
    "bdHWnh+d61/ULeja0Uf4fjT7l/rRY50Z/Z+o8JffaeY43wm+10nN//ucdjwpHL9EPkPe0jz3nvDsKxL3Y5m49jtyPa69KhzbMzn7"
    "vivk97eY498oCAuvbHzu94Xx5CbjT+96MN1OH39rfzr06W8t3Pr0rP4b3vFXm3bfKO9/W/P7Bur8G2Zfd88d3e6tt09fe43Rmbc/"
    "n3++f2h8li8cE3TeHPuPzDhxyantvY/DDHR0W7BJVzTzouucdejF4fwHfq/T+aczZn7H51NPmf784e3x9/Fg0N0nG59tu8y98Hkk"
    "vMdLzvDrqXXrWZPbU65f3w7tf2Jjm34s9mlX04fuDOWf5/gNn23muN8P9n7YjAvLfpO//87meR8O9v2rL+099vIMfPeq/YPrP++5"
    "P+APmvdwrdiRdXjuYEfWO9e9qan7UHh3l/6ytz5/+3i+frc3ZW8K5a99W++x1edmnv8H7dmPR0zfvT6MHRc2urDcsatnfCDoa9OG"
    "/yVjHz6vOCysJSbmzLuD7b2vGefeKOss+HxWmLfeu9WJezX11LrpseUtwoJytgd2Ub+rjSy1iypqIz27qPZ7m4zPsOUp+x2Tj7yk"
    "9/vpYUx4x3Pd7r3O+Zf/YvqeH27aYo38/q6mL42F+vzBYfH78RjOfZf0vzWhTL2Hyr2hTlrH2DPUyAaDJboirCWta+ryu+dm1+Oq"
    "HWF+0+jcWbLuhM8vC/P31yTCeZ9/8/T/H/6o2/3gjpny8fmUn01/n3Tui3pq3VS8eg5KcrbnTRO9x9VGltrFHv9ZbKRnF9V+r9N1"
    "q0aXUvZ7oaRt33GlWUtWHzfn1xa1f2bstWM3x3aM9TsL1qWs70DfAr7GZ511dfom8FV2ie7Alzkx+DPfTsw/vxpif+c2feh1h8t7"
    "bOzpT8P3c5zrnmj62HlhfHqVscunD+ff477mWSbC2tUfmjj2RzP+0yVL29PPM8y7+mZoz51Nf/rcvtn1uvLYYMea9/91sXN3N+WM"
    "hs//+dv48/DYaLiGv6Osz4dxnfdQQV12hvHimy9IP8NAx//Mu7dtx7ZFW+8riAtZ3aFuQdeecOw6dRO6ulL8C+jyuUt6dbxEHjZj"
    "ybdCmW9r+tarnLXHi8Nvv2raYpfOoZu/I8OzjEzG7z8edOapxjaslHbD52PCsauX+PXUuvW8swP5531Fc/1j4bx/e2Xvsccy17+i"
    "z/jjHz9y6Mz/Kd97rNu9RdaOJ5p3/2h4r085/emVzbsfDu06Mof+9ufLOp1VR0d0InNti+H/zmbzfW14xl81N73Lid/dyhyVF02f"
    "c3B+0ly3PBxbuzf+fj4U3h3KWSv95JjGjtz5v9Pflzv+49nNuHhMsDWPmP516xzin3c1dma1jGPLmvnX1WE+dpoTj764md/tC/O9"
    "3XNIR72n8QfOnvDfy8mTaX26v4X1b+iw6jl0m/p/y699/Z9YNNN3au93ZELPY/1C+05bMnp873fG2D/U/L/SOf/u8A5OHZo+R3/n"
    "tbZMlbFHp8/R86f6YfP9h0E/1jj6cHnTVpsX9dbBltmG3JKJ38V0wepXqVAXVB89XVB9zOlXSt5s4hc3Zvz9CyL+EOZiXI/47kj8"
    "eh7bZuZvJfeI1fHNfcR/rK2m7Y3Zf9pea//Vnm9O3I+2WscLa//XOvqv9v/WRf6Y0obkdDjmC1j/olTGHX/E8wXUH8n5Fwsp1tes"
    "lVrflL6m+rv9SG7sjY3dGOvvmai/P30L+BoXO/2avgl8lWViZ+DL3DVUdx/1c3A/+j+rnXJQF96v5j76HlPvKuc7taWf1lZvy/T3"
    "lM2mXU7ZYx7DuamxJCW2jqnxpl/JvfuUTzsXv5W6BV3z9J+6CV3dJ8ehy3Pxy79kYhTj4fvhWM9x9Hwk2OQLFk2fo7/z2i8l4h5/"
    "tXj2+ZD90InQP8ad68ea97zf1MGWmRJdD7VrsrVrrLXyvhMOnfFoffhv1+d1vd1b89f1drvmf3vB+9f1+SHTfzdlrueafxtiYzWM"
    "vcTiP4y92PiPxnNsTEmFZWq8CKLxnyuc+bzGf67a0VsvxpRK5BxZZ9S1R6xbci3TW/PE2iLXG+26ZMk6J9Ynub5+nsEnT2Rw0jXr"
    "mTlhbNTGZzXe6sV8Nd5qY742huuJxmcZI6Yw5huTrS369zZWz9h7LP7P2LuN/2s8/5GE/WeZiheAaPz/eme9VeP/xCAc9OVazI9Y"
    "nzlusSDEdlh8SUxsjJQ2WPEoKrTNikehDaYdrbGXNlbD2AtiLF5chTEYxGo0foN4DuNBXtyIwmM4d1TXlZqyGP/Z6bw31IVxHxsf"
    "SsWbcmKxWsRexfBfxF5Z/JfiuQ5L4JlYpuLFpvqT4L+2OfM2xX8tNuU/ONki/jWDJbFYwANiLzcW+KMWI0MbrHjEnvYJtlnxiLTB"
    "tKNt2staualP21SLTaUvq3jXfiQ39tqxm2M7xnqNr8fE+g70LeBrnOuMA/RN4KtoHB2+DGOn5yTuR/wAcAaKPQBugVgGD/MAbAHx"
    "BhaXUIJzAD6B+Mrvm/ymhzNzzG+3qM8Wq0XsFTBWHq6KGCxgtRS/BTwX8WD3Ju7HY2vCNfwdZRH/9Q7H70ZdiPuy+LAU3qxfyb17"
    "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"
    "/2ucH1iAVPwfOAXFJnhlxuT/AM8TSko="
)
PARAMS = 10000000, 374689, 163308

if __name__ == "__main__":
    verify()
