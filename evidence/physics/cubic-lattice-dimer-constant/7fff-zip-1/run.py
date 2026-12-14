# Modified by 7fff-zip from mikkolaaks0 https://github.com/lefttosolve2/open-math-agents/pull/293779 (Apache-2.0). Increase final rank to 224 and refine entropy grid.
#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Matrix product lower certificate for cubic dimers.

Adapted from Ajaypal260 #284763, commit f24174d3d20d80fbd008f8c3cc0c7a1423fca18e,
and the earlier helical comparisons credited in README.md (Apache-2.0).
Based also on Qwert-ly #286769, 0abeb83e2c760a98cae95491364671d2efcbc1a3.
This version uses an enlarged boundary space and split integer arithmetic
for verifying a matrix-product certificate. See README for the proof.
"""

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as F

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

start = time.monotonic()


def log(*items):
    print(round(time.monotonic() - start, 2), *items, file=sys.stderr, flush=True)


MONO = F(94, 512)
PLANAR = F(595, 512)
HEIGHT = 8
N = 1 << HEIGHT
FULL = N - 1
ENDS = (1 << (HEIGHT - 1)) + 1


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def filling(mask):
    """Exact weights of coverings internal to one z column."""
    if not mask:
        return F(1)
    first = mask & -mask
    rest = mask ^ first
    result = MONO * filling(rest) if first & ENDS else F(0)
    if rest & (2 * first):
        result += filling(rest ^ (2 * first))
    return result


FILL = [filling(i) for i in range(N)]
DEG = [(i & ENDS).bit_count() for i in range(N)]
SUBSETS = [np.array([i for i in range(N) if i & s == i]) for s in range(N)]


def union_product(a, b):
    """Disjoint subset convolution with matrix multiplication."""
    result = np.empty((N, a.shape[1], b.shape[2]), dtype=a.dtype)
    for s, parts in enumerate(SUBSETS):
        # Reversing the sorted submasks sends j to s xor j.
        left = a[parts[::-1]].transpose(1, 0, 2).reshape(a.shape[1], -1)
        result[s] = left @ b[parts].reshape(-1, b.shape[2])
    return result


# Numerical proposal only. The entire section can be replaced with any
# search giving symmetric integer arrays and a positive matrix witness.
ROOT = float(PLANAR) ** (np.array(DEG)[:, None, None] / 2)
MIX = np.array(
    [[0.0 if i & j else float(FILL[FULL ^ i ^ j]) for j in range(N)] for i in range(N)]
)


def act(g, x):
    return union_product(g[::-1], x)[::-1]


def joint(a, b):
    blocks = union_product(a, b)
    return (MIX @ blocks.reshape(N, -1)).reshape(blocks.shape)


def grow(u, v, rank, rng, extra):
    """One corner enlargement and projected eigensolve."""
    h = ROOT * u
    corner = joint(h * v, h)
    d = len(v)
    width = min(2 * rank, rank + 28, N * d)
    z = rng.standard_normal((N, d, width))
    for _ in range(extra + 1):
        y = (ROOT * act(corner, ROOT * z)).reshape(N * d, width)
        q = np.linalg.qr(y, mode="reduced")[0]
        del y
        z = q.reshape(N, d, width)
    reduced = q.T @ (ROOT * act(corner, ROOT * z)).reshape(N * d, width)
    eigen, vectors = np.linalg.eigh((reduced + reduced.T) / 2)
    keep = np.argsort(abs(eigen))[::-1][:rank]
    v = eigen[keep] / max(abs(eigen))
    w = (q @ vectors[:, keep]).reshape(N, d, -1) * ROOT
    t = act(joint(w.transpose(0, 2, 1), h), w) * ROOT
    u = t + t.transpose(0, 2, 1)
    return u / np.linalg.norm(u), v


def propose():
    rng = np.random.default_rng(44)
    a = np.ones((N, 1, 1))
    v = np.ones(1)
    for d, steps, extra in [
        (16, 6, 1),
        (32, 4, 1),
        (56, 4, 1),
        (88, 4, 1),
        (128, 3, 1),
        (164, 3, 1),
        (224, 3, 2),
    ]:
        log("corner rank", d)
        for _ in range(steps):
            a, v = grow(a, v, d, rng, extra)
    h = ROOT * a
    b = (a * v).transpose(0, 2, 1) * v
    log("second trial")
    for _ in range(9):
        image = ROOT * act(joint(h, ROOT * b), h)
        b = image / np.linalg.norm(image)
    # Absorb the square roots into the integers, so the final local
    # numerator has no radicals. The absolute scales cancel separately.
    scale = 1 << 24
    ai = np.rint(h * scale).astype(np.int64)
    bi = np.rint((b + b.transpose(0, 2, 1)) * ROOT * (scale // 2)).astype(np.int64)
    # Recompute a norm witness using the quantized A.
    z = ai.astype(float) / scale / ROOT
    r = np.diag(v * v)
    for _ in range(55):
        t = np.sum(z @ r @ z, axis=0)
        q = np.linalg.norm(t)
        r = (t + t.T) * (0.5 / q)
    ri = np.rint(r * 2**53).astype(np.int64)
    limit = F(math.ceil((q + 1.0e-11) * scale**2 * 10**6), 10**6)
    return ai, bi, ri, limit


def positive(g):
    """Prove positivity using integer lower bounds on Schur complements."""
    require(g.dtype == object and np.array_equal(g, g.T))
    # Multiplying by a positive scalar reduces the relative rounding cost.
    g = g * (1 << 48)
    while len(g):
        pivot = g[0, 0]
        require(isinstance(pivot, int) and pivot > 0)
        if len(g) == 1:
            return
        v = g[1:, 0]
        # S = trailing block - v v^T / pivot. Floor entrywise, then pay
        # a diagonal correction for the norm of the symmetric rounding error.
        g = g[1:, 1:] + ((-v[:, None]) * v[None, :]) // pivot
        ix = np.arange(len(g))
        g[ix, ix] -= len(g)


def small_parts(m, bits, count):
    """Signed expansion, including a signed most significant digit."""
    radix = 1 << bits
    rest = m
    parts = []
    for _ in range(count - 1):
        limb = ((rest + radix // 2) % radix) - radix // 2
        parts.append(limb.astype(np.float64))
        rest = (rest - limb) // radix
    require(rest.min() >= -(radix // 2) and rest.max() <= radix // 2)
    parts.append(rest.astype(np.float64))
    return parts


def norm_certificate(a, r, limit):
    d = a.shape[1]
    require(d <= 256 and r.shape == (d, d) and r.dtype == np.int64)
    require(limit > 0 and r.min() >= -(1 << 54) and r.max() <= 1 << 54)
    require(a.min() >= -(1 << 24) and a.max() <= 1 << 24)
    planes = small_parts(r, 11, 5)
    r = r.astype(object)
    positive(r)
    log("norm test")
    parts = small_parts(a, 13, 2)
    u, v = parts
    # For each array of up to 256 mask products, sum only after
    # conversion to integers. A single entry is at most 2^50.
    terms = np.zeros((3, d, d), dtype=object)
    labels = np.array(DEG)
    for k, limb in enumerate(planes):
        l = u @ limb
        h = v @ limb
        for powers, left, right in ((0,l,u),(1,l,v),(2,h,v)):
            val = (left @ right).astype(np.int64)
            for i in range(3):
                w = val[labels == i].sum(axis=0)
                if powers == 1:
                    w = w + w.T
                terms[i] += w.astype(object) * (1 << (11*k + 13*powers))
            del val
        del l, h
    p, q = PLANAR.numerator, PLANAR.denominator
    e = p * p * terms[0] + p * q * terms[1] + q * q * terms[2]
    positive(r * (limit.numerator * p**2) - e * limit.denominator)
    log("norm certified")


def rayleigh(a, b):
    d = a.shape[1]
    require(0 < d <= 256 and a.shape == b.shape == (N, d, d))
    for t in (a,b):
        require(t.dtype == np.int64 and np.array_equal(t, t.transpose(0, 2, 1)))
        require(t.min() >= -(1 << 24) and t.max() <= (1 << 24))
    # A left mask uniquely fixes its complementary right mask.
    caps = [int(np.abs(t).max()) for t in a]
    absolute = d * sum(caps) * int(np.abs(b).max())
    require(absolute < 1 << 62)
    log("convolution absolute bound", absolute)
    x = np.zeros_like(a, dtype=np.uint64)
    for k, u in enumerate(small_parts(a, 13, 2)):
        for l, v in enumerate(small_parts(b, 13, 2)):
            plane = union_product(u, v).astype(np.int64)
            # Multiply and add as residues modulo 2^64. The final
            # magnitude test above uniquely determines the signed lift.
            x += plane.view(np.uint64) << (13 * (k + l))
            del plane
    del u, v
    x = x.view(np.int64)
    log("mask products", int(np.abs(x).max()))
    norm = sum(F(sum(map(int, np.sum(z*z, axis=1)))) / PLANAR ** deg
               for z, deg in zip(b, DEG))
    # Decompose Y into digit planes. Form simultaneous trace inner
    # products by one Gram-style product with transposed right masks.
    shifts = small_parts(x, 16, 4)
    del x
    weights = [(i,j,FILL[FULL ^ i ^ j]) for i in range(N)
               for j in range(N) if i & j == 0 and FILL[FULL ^ i ^ j]]
    value = F(0)
    for k, g in enumerate(shifts):
        gt = g.transpose(0,2,1).reshape(N,-1).T
        for l in range(k+1):
            gram = (shifts[l].reshape(N,-1) @ gt).astype(np.int64)
            part = sum(w * int(gram[i,j]) for i,j,w in weights)
            value += part * (1 if k==l else 2) * (1 << (16*(l+k)))
    require(norm > 0 and value > 0)
    return value / norm


def slab():
    a, b, r, limit = propose()
    score = rayleigh(a, b)
    log("checking norm", float(score / limit))
    norm_certificate(a, r, limit)
    return score / limit


# Two-layer helical quotient. The new state is (swap(p), j union q, h).
def swap(x):
    return ((x & 1) << 1) | (x >> 1)


def gate():
    mat = np.zeros((4, 4, 4, 4), dtype=np.int64)
    for j, i, p, q in itertools.product(range(4), repeat=4):
        if (i & p) or ((i | p) & q) or (q & j):
            continue
        rest = 3 ^ i ^ p ^ q
        f = PLANAR ** (p | q).bit_count() * (MONO ** rest.bit_count() + (rest == 3))
        n = f * (1 << 30)
        require(n.denominator == 1 and 0 <= n.numerator < 1 << 33)
        mat[j, i, swap(p), j | q] += n.numerator
    return mat.reshape(16, 16)


def turn(mat, source, out, *, certify=False):
    n = len(source) // 16
    src = source.reshape(16, n)
    dst = out.reshape(4, n, 4)
    batch = 1 << 15
    for start in range(0, n, batch):
        tile = src[:, start : start + batch]
        if certify:
            block = np.zeros_like(tile)
            for row, values in enumerate(mat):
                for col, value in enumerate(values):
                    if value:
                        block[row] += value * tile[col]
        else:
            block = mat @ tile
        dst[:, start : start + batch, :] = block.reshape(4, 4, -1).transpose(0, 2, 1)


def helical():
    mat = gate()
    q = np.ones(4**12, dtype=np.float32)
    image = np.empty_like(q)
    for i in range(330):
        if i == 185:
            q = q.astype(np.float64)
            image = np.empty_like(q)
        turn(mat.astype(q.dtype), q, image)
        image /= image[0]
        q, image = image, q
    del image
    x = np.rint(q * ((1 << 52) / q.max())).astype(np.int64)
    del q
    # Exact base-2^26 comparison, with the low digit carried by floor.
    base = 1 << 26
    require(x.min() > 0 and x.max() <= 1 << 52)
    require(mat.min() >= 0 and int(mat.sum(axis=1).max()) < 1 << 33)
    hi, lo = x // base, x % base
    yh, yl = np.empty_like(x), np.empty_like(x)
    turn(mat, hi, yh, certify=True)
    turn(mat, lo, yl, certify=True)
    mu = 0
    step = 1 << 17
    for i in range(0, len(x), step):
        s = slice(i, i + step)
        values = (yh[s].astype(float) * base + yl[s]) / x[s]
        mu = max(mu, int(np.ceil(np.max(values))) + 1)
    require(0 < mu < 1 << 33)
    for i in range(0, len(x), step):
        s = slice(i, i + step)
        require(np.all(yh[s] - hi[s] * mu <= (lo[s] * mu - yl[s]) // base))
    return F(mu, 1 << 30)


def exp_upper(x):
    require(0 < x < 3)
    term = total = F(1)
    for i in range(1, 61):
        term *= x / i
        total += term
    return total + term * x / 61 / (1 - x / 62)


def main():
    p = slab()
    log("Eight-layer base >=", p)
    c = helical()
    log("Two-layer base <=", c)
    # Strict proof using rational Taylor majorants only.
    grid = 10**14
    low, high = 44000000000000, 46000000000000
    while high - low > 1:
        mid = (high + low) // 2
        if exp_upper(F(6 * mid, grid)) <= p / c:
            low = mid
        else:
            high = mid
    require(exp_upper(F(6 * low, grid)) <= p / c)
    print(json.dumps({"interval": [str(F(low, grid)), "0.4576"]}))


if __name__ == "__main__":
    main()
