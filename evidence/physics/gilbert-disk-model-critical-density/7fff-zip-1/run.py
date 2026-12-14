# Modified by 7fff-zip from TataSatyaPratheek https://github.com/lefttosolve2/open-math-agents/pull/292853 (Apache-2.0). Increase kernel scale to 7700 and intensity to 17693/20000.
"""Gilbert graph lower test, building on #292853, #284633, #286568 and #283349. See README.md."""

import json
import os
import sys
import time
from fractions import Fraction
from math import isqrt

for name in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[name] = "1"
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
if np.dtype(int).itemsize != 8:
    raise RuntimeError("Use the specified 64-bit NumPy environment.")
start = time.monotonic()


def log(*args):
    print(round(time.monotonic() - start, 2), *args, file=sys.stderr, flush=True)


def lower_bound():
    # The angles for the two consecutive turns are indexed by L and M.
    # The lengths for the two most recent steps use F and N.
    N, F, L, M, R, U = 640, 128, 256, 1024, 250, 4096
    LAM, DEN = 17693, 20000
    D, K = 12000, 7700
    T, S = 65536, 10**9
    P0, P1 = 3141592653, 3141592654
    G, E = 100000, 1000000
    P, Q = 167772161, 469762049
    Z = 2 * N * N * M * K * DEN * S // (LAM * P1)
    BATCH = 10
    assert N % F == M % L == T % (2 * L) == 0 and L & (L - 1) == 0
    assert N >= 2 * L and M >= 2 * L and L >= 64
    assert 2 * N * N * M * K * D < P * Q
    assert 9 * (F * R) ** 2 * (S + 12) < 2**63
    assert 4 * R**2 * U**2 * (S // 1000) < 2**63
    assert 6 * T * U**2 * (G * LAM * P0 // (DEN * S)) < 2**63
    assert S * DEN % G == 0
    assert (2 * P1 + S + 32) * LAM < 2**63
    assert K * (E + 32)**2 < 2**63
    assert D * Z < 2**63

    def ix(n):
        return np.arange(n, dtype=np.int64)

    def ceildiv(x, den):
        return -((-x) // den)

    def cosine(i, d):
        """Approximate S*cos(pi*i/d) for indices in [0,d]. Error <= 12."""
        x = P0 * np.minimum(i, d - i) // d
        y = S
        for j in range(20, 0, -2):
            y = S - (y * x // (S * j)) * x // (S * (j - 1))
        return np.where(2 * i <= d, y, -y)

    COS = cosine(ix(T + 1), T)
    LO = np.minimum.accumulate(COS - 12)
    HI = np.maximum.accumulate((COS + 12)[::-1])[::-1]

    def arclo(x, y):
        """Lower bound, in pi/T units, on acos(clip(x/y)) for y>0."""
        j = (
            np.searchsorted(-LO, -(ceildiv(x * (S // 1000), y) * 1000), side="right")
            - 1
        )
        return np.where(x <= -y, T, np.maximum(0, j))

    def funcs():
        """Upper bounds on E times e, exp(-t) and the running maximum of h."""
        ts = ix(2 * G + 1)
        scale = 10**11
        y = scale
        for j in range(20, 1, -1):
            y = scale - y * ts // (j * G)
        ep = scale - y * ts // G
        weight = ceildiv(y + 12, scale // E)
        void = ceildiv(ep + 12, scale // E)
        tax = np.maximum.accumulate(ceildiv(y - ep + 24, scale // E)) + 12
        return weight, void, tax

    WEIGHT, VOID, TAX = funcs()

    def lens(t, den):
        """Lower/upper bounds on G * lambda * lens(t/den), 1 <= t/den <= 2."""

        def area(j, pi, pad):
            return 2 * j * pi // T - COS[np.abs(T // 2 - 2 * j)] + pad

        p = arclo(t, 2 * den)
        q = T - arclo(-t, 2 * den)
        lower = np.maximum(0, area(p, P0, -12))
        upper = area(q, P1, 13)
        return lower * LAM // (S * DEN // G), ceildiv(upper * LAM, S * DEN // G)

    def hinge(h, w, delta):
        """Sum w*(h-x)_+ on the row-specific shifted grid x=j*T/L+delta."""
        step = T // L
        t = np.maximum(0, h - delta)
        i, a = t // step, t % step
        width = 2 * L + 2
        hist = np.zeros((R, width), np.int64)
        j = (i + ix(R)[:, None] * width).ravel()
        np.add.at(hist.ravel(), j, (w * (step - a)).ravel())
        np.add.at(hist.ravel(), j + 1, (w * a).ravel())
        c = np.cumsum(hist[:, ::-1], axis=1)
        return np.cumsum(c, axis=1)[:, ::-1][:, 2 : L + 1]

    def kernels():
        """K times the regular kernel. Zero encodes a forced terminal chord."""
        # u in [i/U,(i+1)/U]. r and a enter through opposite inequalities.
        r = R + ix(R)[:, None] + 1
        u = ix(U)[None, :]

        def cap(i):
            num = (r * r - R * R) * U * U + i * i * R * R
            den = 2 * r * i * R * U
            return arclo(num, np.maximum(1, den))

        p = np.minimum(cap(u), cap(u + 1))
        p[:, 0] = 0
        a = ix(F)[:, None]
        q = arclo(
            (F * F - a * a) * U * U - u * u * F * F, np.maximum(1, 2 * a * u * F * U)
        )
        q[:, 0] = q[0, :] = 0
        # A retained sector in row j has radius at least max(1,1+j/R-.007).
        # Outward rounding of 65/r in angle units pi/T gives the extra allowance
        # beyond one whole bin for the two half-widths.
        assert (N, M, L, T, R) == (640, 1024, 256, 65536, 250)
        delta = ceildiv(65000, np.maximum(1000, 993 + 4 * ix(R)[:, None]))
        step = T // L
        high = (ix(L - 1) + 1) * step + delta
        loangle = np.maximum(0, (ix(L + 1) - 1) * step - delta)
        ca = HI[loangle]
        rad = 4096
        xlo, xhi = lens(rad + ix(rad + 1), rad)
        assert xhi.max() < 120000
        penalty = VOID[xlo // 14]
        table = np.empty((F, R, L + 1), dtype=np.int32)
        cuts = (rad + ix(rad + 1)) ** 2 * (S * (F * R) ** 2 // rad**2)
        # For t<=1 use a separate exact squared-distance comparison.
        w = 2 * u + 1
        for i in range(F):
            h = p + q[i]
            coef = np.empty((R, L + 1), dtype=np.int64)
            a = hinge(h, w, delta) - hinge(np.abs(p - q[i]), w, delta)
            a += np.sum(w * (h - 2 * T), axis=1)[:, None] + high * U**2
            coef[:, :-2] = a + hinge(2 * T - h, w, delta)
            # The last two upper angles are clipped to pi.
            coef[:, -2:] = 2 * np.sum(w * np.maximum(0, h - T), axis=1)[:, None]
            assert np.all(coef >= 0)
            # Round G*lambda*pi down, then apply polar area weights.
            x = coef * (G * LAM * P0 // (DEN * S)) // (2 * T * U**2)

            def dist(j):
                return S * ((j * R) ** 2 + (F * r) ** 2) + 2 * j * R * F * r * ca

            d2 = np.maximum(dist(i), dist(i + 1))
            k = np.minimum(rad, np.searchsorted(cuts, d2))
            val = ceildiv(K * WEIGHT[x] * penalty[k], E * E)
            val = np.minimum(K, val)
            table[i] = np.where(d2 <= S * (F * R) ** 2, 0, val)
        return table

    def bins():
        """Upper radius bin, midpoint direction bin and full-lens tax."""
        assert R * (L // 2) < 32768 and S * N * N % (R * R) == 0
        cuts = (R + ix(R + 1)) ** 2 * (S * N * N // (R * R))
        up = cosine(ix(M), M) + 12
        down = cosine(ix(M) + 1, M) - 12
        co = cosine(2 * ix(M) + 1, 2 * M)
        si = cosine(np.abs(M - 2 * ix(M) - 1), 2 * M)
        angle = (ix(L // 2 - 1) + 1) * (T // L)
        tan = COS[T // 2 - angle] * E // COS[angle]
        assert np.all(np.diff(tan) > 0) and np.all(si > 0)
        cost = ceildiv(K * TAX[lens(R + ix(R + 1), R)[1]], E)
        assert 0 <= cost.min() <= cost.max() <= K
        s = ix(N)[:, None]
        turn_x, turn_y = (2 * s + 1) * co, (2 * s + 1) * si
        w = np.empty(N, dtype=np.int64)
        index = np.empty((N, N, M), dtype=np.int16)
        for b in range(N):
            d2 = S * ((b + 1) ** 2 + (s + 1) ** 2) + 2 * (b + 1) * (s + 1) * up
            a = np.minimum(R - 1, np.searchsorted(cuts[1:], d2))
            phi = np.searchsorted(
                tan, (turn_y * E) // np.maximum(1, (2 * b + 1) * S + turn_x)
            )
            index[b] = np.where(d2 <= cuts[0], -1, a * (L // 2) + phi)
            low = S * (b * b + s * s) + 2 * b * s * down
            k = np.maximum(0, np.searchsorted(cuts, low, side="right") - 1)
            bound = np.sum(np.where(d2 > cuts[0], (2 * s + 1) * cost[k], 0))
            w[b] = (2 * D * bound) // Z + 1
        assert 0 < w.min() and 2 * w.max() < D
        assert index.min() >= -1 and index.max() < R * (L // 2)
        return index, w

    def blocks():
        for i in range(0, N, BATCH):
            yield i, min(i + BATCH, N)

    def histogram(idx, x, i, j, exact):
        """Pair the direction bins k and -k-1. Exclude the sentinel -1."""
        h = np.zeros((j - i, R, 2 * L), np.int64 if exact else np.float64)
        w = 2 * ix(N)[:, None] + 1
        last = -1
        for b in range(i, j):
            prev = b * F // N
            if prev != last:
                if x.ndim == 1:
                    u = np.broadcast_to(w * x[:, None], (N, M)).ravel()
                else:
                    u = (w * x[prev].T.repeat(M // L, axis=1)).ravel()
                last = prev
            if exact:
                row = np.zeros(R * (L // 2) + 1, dtype=np.int64)
                np.add.at(row, idx[b].ravel(), u)
                val = row[:-1]
            else:
                val = np.bincount(idx[b].ravel() + 1, u, minlength=R * (L // 2) + 1)[1:]
            h[b - i, :, : L // 2] = val.reshape(R, L // 2)
        h[:, :, -L // 2 :] = h[:, :, : L // 2][:, :, ::-1]
        return h

    def mirror(k):
        return np.concatenate((k, k[..., 1:-1][..., ::-1]), axis=-1)

    def approx(k, idx, w):
        """Heuristic iteration only. Nothing returned here is trusted."""

        def fft(x):
            return np.fft.rfft(x, axis=2).real.transpose(2, 0, 1).copy()

        def op(hat, x):
            y = np.empty((F, L, N))
            for i, j in blocks():
                h = histogram(idx, x, i, j, False)
                t = np.fft.rfft(h, axis=2).transpose(2, 1, 0)
                r = hat @ t.real.copy() + 1j * (hat @ t.imag.copy())
                y[:, :, i:j] = np.fft.irfft(r.transpose(1, 2, 0), axis=2)[
                    :, :, :L
                ].transpose(0, 2, 1)
            y /= Z  # in place (PR 283349: return y/Z); same values, one array less
            return y

        ghost = op(fft(mirror(k == 0)), K * w)
        normal = fft(mirror(k))
        v = np.broadcast_to((ix(N) + 1) * D / N, (F, L, N))
        for _ in range(8):
            # In place; the same operations in the same order as PR 283349:
            # y = np.maximum(op(normal,v)+ghost,2*w+1), v = y/rho.
            y = op(normal, v)
            y += ghost
            np.maximum(y, 2 * w + 1, out=y)
            rho = y.max() / D
            # Diagnostic maximum of y/v taken block by block (memory only; same value).
            log("search", rho, max(float((y[:, :, i:j] / v[:, :, i:j]).max()) for i, j in blocks()))
            y /= rho
            v = y
        # In place (memory only): the same values as np.minimum(D, np.ceil(v)).astype(np.int64).
        np.ceil(v, out=v)
        np.minimum(v, D, out=v)
        v = v.astype(np.int64)
        log("candidate range", v.min(), v.max())
        return v

    def roots(p):
        """Powers of a primitive 2L-th root. A half-turn is minus one."""
        m = 2 * L
        w = pow(3, (p - 1) // m, p)
        assert pow(w, L, p) == p - 1
        pw = np.array([pow(w, j, p) for j in range(m)], np.int64)
        assert int(pw.sum()) % p == 0
        return pw

    def transform(x, p, pw, inv=False):
        # Bit reversal followed by radix-two butterflies, on the last axis.
        m = 2 * L
        rev = ix(m) * 0
        a = ix(m)
        while a.max() > 0:
            rev = 2 * rev + a % 2
            a //= 2
        y = np.ascontiguousarray(x[..., rev], dtype=np.int64) % p
        r = 1
        while r < m:
            z = y.reshape(-1, m // (2 * r), 2, r)
            lo, hi = z[:, :, 0, :], z[:, :, 1, :]
            u = hi * pw[(1 if not inv else -1) * ix(r) * (L // r)] % p
            hi[:] = (lo - u) % p
            lo[:] = (lo + u) % p
            r *= 2
        if inv:
            y = y * pow(m, -1, p) % p
        return y

    def kernel_transform(k, p, pw):
        """Transforms of both kernels modulo p (the first half of residue() in PR 283349)."""
        # Shape (angular frequency, previous-length index, radial index).
        a = np.empty((L + 1, F, 2 * R), np.int64)
        for i in range(0, F, 8):
            j = min(F, i + 8)
            for off, part in [(0, k[i:j]), (R, K * (k[i:j] == 0))]:
                ft = transform(mirror(part), p, pw)
                a[:, i:j, off : off + R] = ft[..., : L + 1].transpose(2, 0, 1)
        return a

    def block_residue(a, idx, w, v, p, pw, i, j):
        """The convolution sums modulo p for the length bins i..j-1 (the block loop of residue() in
        PR 283349, unchanged): returns shape (F, L, j-i)."""
        b = np.empty((L + 1, j - i, 2 * R), np.int64)
        for off, x in [(0, v), (R, w)]:
            ft = transform(histogram(idx, x, i, j, True), p, pw)
            b[:, :, off : off + R] = ft[..., : L + 1].transpose(2, 0, 1)
            del ft
        y = np.zeros((L + 1, F, j - i), np.int64)
        for start in range(0, 2 * R, 32):
            cut = slice(start, start + 32)
            y = (y + a[:, :, cut] @ b[:, :, cut].transpose(0, 2, 1)) % p
        # The output is symmetric under j -> -1-j.
        whole = np.empty((F, j - i, 2 * L), np.int64)
        whole[:, :, : L + 1] = y.transpose(1, 2, 0)
        whole[:, :, L + 1 :] = (whole[:, :, L - 1 : 0 : -1] * pw[L - 1 : 0 : -1]) % p
        return transform(whole, p, pw, True)[:, :, :L].transpose(0, 2, 1)

    def spot_check(k, idx, w, v, kept):
        """Cross-check both signs directly without any transforms or grouping."""
        s, theta = ix(N)[:, None], ix(M)
        for b in (0, N // 3, 2 * N // 3, N - 1):
            good = idx[b] >= 0
            r, phi = np.divmod(np.maximum(0, idx[b]).astype(np.int64), L // 2)
            next_v = v[b * F // N, theta * L // M, s]
            for a, alpha in [
                (0, 0),
                (F // 2, L // 2),
                (F - 1, 2 * L // 3),
                (F - 1, L - 1),
            ]:
                total = 0
                for turn in (alpha - phi, alpha + phi + 1):
                    turn = np.minimum(np.abs(turn), 2 * L - np.abs(turn))
                    entry = k[a, r, turn]
                    weight = np.where(entry == 0, K * w[s], entry * next_v)
                    total += int(np.sum((2 * s + 1) * good * weight))
                assert total == kept[b][a, alpha]

    def certify(k, idx, w, v):
        """As in PR 283349, but the two residues, the Chinese remaindering and the strict test are done
        block by block over the length bins, so the full residue arrays are never held at once."""
        assert np.all(v > 0) and v.max() <= D
        assert np.all(2 * w <= v)
        assert k.min() >= 0 and k.max() <= K
        assert 32 * (Q - 1) ** 2 + Q < 2**63
        pwP, pwQ = roots(P), roots(Q)
        aP = kernel_transform(k, P, pwP)
        aQ = kernel_transform(k, Q, pwQ)
        inv = pow(Q, -1, P)
        spots = (0, N // 3, 2 * N // 3, N - 1)
        kept = {}
        worst = 0.0
        for i, j in blocks():
            a = block_residue(aP, idx, w, v, P, pwP, i, j)
            b = block_residue(aQ, idx, w, v, Q, pwQ, i, j)
            # Chinese remaindering. Unreduced values <= 2MN^2 KD < PQ.
            y = b + Q * ((a - b) * inv % P)
            assert np.all(y <= 2 * N * N * M * K * D)
            assert np.all(y < v[:, :, i:j] * Z)
            worst = max(worst, float((y / (v[:, :, i:j] * Z)).max()))
            for s in spots:
                if i <= s < j:
                    kept[s] = y[:, :, s - i].copy()
        log("residues and strict test", P, Q)
        log("maximum upper ratio (diagnostic)", worst)
        spot_check(k, idx, w, v, kept)

    k = kernels()
    log("kernel", k.shape)
    g, w = bins()
    log("tax", w.min(), w.max())
    v = approx(k, g, w)
    certify(k, g, w, v)
    return Fraction(LAM, DEN)


if __name__ == "__main__":
    lo = lower_bound()
    print(json.dumps({"interval": [str(lo), "3.372"]}))
