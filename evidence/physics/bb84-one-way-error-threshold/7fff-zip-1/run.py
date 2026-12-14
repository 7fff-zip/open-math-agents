# Modified by 7fff-zip from xor2k https://github.com/lefttosolve2/open-math-agents/pull/285306 (Apache-2.0). Refine the error rate, greedy partition and upper rounding.
#!/usr/bin/env python3
"""
Rigorous interval-arithmetic certification of the BB84 one-way error threshold:
    p* in [6567/50000, 146446609407/1000000000000] = [0.13134, 0.146446609407].

Lower bound (p* >= 6567/50000 = 0.13134):
  - Explicit 8-qubit correlated 3-point noisy preprocessing channel (X^8 -> V_1, U_1)
    with exact rational weights w = (1/6, 2/3, 1/6) and flip probabilities
    q = (2326/10000, 4470/10000, 6613/10000), concatenated with an explicit finite
    M_0-block outer repetition code (block length n = 8 * M_0).
  - Rigorous Schur-Weyl two-mode spin-j polynomial evaluation in mpmath.iv.
  - Rigorous CPTP monotonicity reduction across y in [0, p]:
      * On [y_lo, y_hi] subset [0, p/2]: Q_{1/2}(c0(y), c1(y)) >= Q_{1/2}(c0(y_lo), c1(y_hi)).
      * On [p/2, p]: Q_{1/2}(c0(y), c1(y)) >= Q_{1/2}(c0(p/2), 0).
  - Rigorous Powers-Stormer lower bound on Tr(sqrt(M_0) Z sqrt(M_0) Z) for every
    spin sector using an explicitly PSD factor S_0 = F F^T in mpmath.iv.
  - Rigorous finite-M_0 lower bound on r(p) = inf_{y in [0, p]} r(q(p, y)) > 0
    via Audenaert (2014, Thm. 14), Nussbaum-Szkola (2009), and the uniform
    variance bound sigma_L^2 <= 32 / (e^2 * Q_{1/2}).

Upper bound (p* <= 146446609407/1000000000000 = 0.146446609407):
  - Explicit rank-2 three-qubit symmetric extension rho_{A B1 B2} = |c0><c0| + |c1><c1|
    (phase-covariant BB84 cloner rotated to the X-Z plane), verified in mpmath.iv
    at 30 digits: PSD by construction, trace 1, SWAP_{B1 B2}-invariant, and Bell-diagonal
    marginal Tr_{B2}(rho_{A B1 B2}) with p_Z = p_X = (2 - sqrt(2))/4 < 146446609407/1000000000000.
  - Convex mixture (1 - t) rho_{A B1 B2} + t (I_8 / 8) yields an explicit symmetric
    extension for every p in [146446609407/1000000000000, 1/2], proving r(p) = 0 for all p >= u.
"""

import json
import math
import sys
import time
import numpy as np
import mpmath as mp


# ---------------------------------------------------------------------------
# Protocol parameters (exact rationals)
# ---------------------------------------------------------------------------
P_LO_NUM, P_LO_DEN = 6567, 50000
P_HI_NUM, P_HI_DEN = 146446609407, 1000000000000

M_INNER = 8
W_RATS = [(1, 6), (2, 3), (1, 6)]
Q_RATS = [(2326, 10000), (4470, 10000), (6613, 10000)]

FACT = [math.factorial(i) for i in range(M_INNER + 1)]
COMB = [[math.comb(n, k) for k in range(n + 1)] for n in range(M_INNER + 1)]


# ---------------------------------------------------------------------------
# Fast float64 helpers (used ONLY to choose the greedy partition of [0, p/2]
# and to propose approximate PSD square-root factors F; ALL verification is
# performed rigorously in mpmath.iv!)
# ---------------------------------------------------------------------------
def spin_j_poly_f64(j_int2, c, q, m_sub, k_sub):
    if m_sub == 0:
        return np.array([[1.0]])
    n = j_int2
    alpha = 0.5 * (1.0 + c)
    gamma = 0.5 * (1.0 - c)
    one_m_c2 = max(0.0, 1.0 - c * c)
    beta = 0.5 * (1.0 - 2.0 * q) * math.sqrt(one_m_c2)
    det_pow = (q * (1.0 - q) * one_m_c2) ** k_sub
    M = np.zeros((n + 1, n + 1))
    for r in range(n + 1):
        for s in range(r, n + 1):
            pref = math.sqrt(FACT[r] * FACT[n - r] * FACT[s] * FACT[n - s])
            tot = 0.0
            for t in range(max(0, r + s - n), min(r, s) + 1):
                denom = FACT[t] * FACT[r - t] * FACT[s - t] * FACT[n - r - s + t]
                tot += (alpha ** (n - r - s + t)) * (beta ** (r + s - 2 * t)) * (gamma ** t) / denom
            val = det_pow * pref * tot
            M[r, s] = M[s, r] = val
    return M


def eval_Q_f64(p, c0, c1, qs, ws):
    m = M_INNER
    cache0 = {
        (ms, ks): [spin_j_poly_f64(ms - 2 * ks, c0, q, ms, ks) for q in qs]
        for ms in range(m + 1)
        for ks in range(ms // 2 + 1)
    }
    cache1 = {
        (ms, ks): [spin_j_poly_f64(ms - 2 * ks, c1, q, ms, ks) for q in qs]
        for ms in range(m + 1)
        for ks in range(ms // 2 + 1)
    }
    Q_eve = 0.0
    for k in range(m + 1):
        m0 = m - k
        m1 = k
        pk = COMB[m][k] * (p ** k) * ((1.0 - p) ** m0)
        if pk < 1e-6:
            continue
        for k0 in range(m0 // 2 + 1):
            j0_2 = m0 - 2 * k0
            mu0 = COMB[m0][k0] * (j0_2 + 1) / (m0 - k0 + 1)
            d0 = j0_2 + 1
            sgn0 = np.array([1.0 if i % 2 == 0 else -1.0 for i in range(d0)])
            for k1 in range(m1 // 2 + 1):
                j1_2 = m1 - 2 * k1
                mu1 = COMB[m1][k1] * (j1_2 + 1) / (m1 - k1 + 1)
                d1 = j1_2 + 1
                sgn1 = np.array([1.0 if i % 2 == 0 else -1.0 for i in range(d1)])
                M0 = sum(ws[t] * np.kron(cache0[(m0, k0)][t], cache1[(m1, k1)][t]) for t in range(len(qs)))
                sgn = np.kron(sgn0, sgn1)
                ev, V = np.linalg.eigh(0.5 * (M0 + M0.T))
                ev = np.maximum(ev, 0.0)
                sq0 = (V * np.sqrt(ev)) @ V.T
                sq1 = (sgn[:, None] * sq0) * sgn[None, :]
                Q_eve += pk * mu0 * mu1 * float(np.trace(sq0 @ sq1))
    return Q_eve


def eval_Z_f64(p, qs, ws):
    m = M_INNER
    b0 = np.zeros(m + 1)
    b1 = np.zeros(m + 1)
    for q, w in zip(qs, ws):
        pe = p * (1.0 - q) + (1.0 - p) * q
        for u in range(m + 1):
            cu = COMB[m][u]
            b0[u] += w * cu * (pe ** u) * ((1.0 - pe) ** (m - u))
            b1[u] += w * cu * ((1.0 - pe) ** u) * (pe ** (m - u))
    return float(np.sum(np.sqrt(np.maximum(0.0, b0 * b1))))


def build_greedy_partition_f64(p, qs, ws, margin=2.0e-7):
    """Build an explicit list of rational-friendly endpoints covering [0, p/2]."""
    Zb = eval_Z_f64(p, qs, ws)
    target_num = P_LO_NUM
    target_den = 2 * P_LO_DEN  # p / 2
    # Scale all endpoints onto an exact integer grid of denominator DEN_Y = 2 * 10^8
    DEN_Y = 200_000_000
    target_int = (P_LO_NUM * DEN_Y) // (2 * P_LO_DEN)
    assert target_int * (2 * P_LO_DEN) == P_LO_NUM * DEN_Y

    pts_int = [0]
    ylo_int = 0
    while ylo_int < target_int:
        ylo = ylo_int / DEN_Y
        c0 = (1.0 - 3.0 * p + 2.0 * ylo) / (1.0 - p)
        if eval_Q_f64(p, c0, 0.0, qs, ws) > Zb + margin:
            pts_int.append(target_int)
            break
        lo, hi = ylo_int, target_int
        for _ in range(16):
            mid = (lo + hi) // 2
            if mid == lo:
                break
            c1 = (p - 2.0 * (mid / DEN_Y)) / p
            if eval_Q_f64(p, c0, c1, qs, ws) > Zb + margin:
                lo = mid
            else:
                hi = mid
        if lo <= ylo_int:
            raise RuntimeError(f"Greedy partition stalled at y={ylo}")
        pts_int.append(lo)
        ylo_int = lo
    return pts_int, DEN_Y


# ---------------------------------------------------------------------------
# Rigorous mpmath.iv verification of Q_{1/2}(c0, c1) and Z_Bob
# ---------------------------------------------------------------------------
def spin_j_poly_iv(j_int2, c_iv, q_iv, m_sub, k_sub):
    if m_sub == 0:
        return [[mp.iv.mpf(1)]]
    n = j_int2
    one = mp.iv.mpf(1)
    half = mp.iv.mpf("0.5")
    alpha = half * (one + c_iv)
    gamma = half * (one - c_iv)
    one_m_c2 = one - c_iv * c_iv
    if float(one_m_c2.a) < 0.0:
        one_m_c2 = mp.iv.mpf([0, one_m_c2.b])
    beta = half * (one - 2 * q_iv) * mp.iv.sqrt(one_m_c2)
    det_pow = (q_iv * (one - q_iv) * one_m_c2) ** k_sub

    ap = [one]
    bp = [one]
    gp = [one]
    for _ in range(n):
        ap.append(ap[-1] * alpha)
        bp.append(bp[-1] * beta)
        gp.append(gp[-1] * gamma)

    M = [[None] * (n + 1) for _ in range(n + 1)]
    for r in range(n + 1):
        for s in range(r, n + 1):
            pref = mp.iv.sqrt(mp.iv.mpf(FACT[r] * FACT[n - r] * FACT[s] * FACT[n - s]))
            tot = mp.iv.mpf(0)
            for t in range(max(0, r + s - n), min(r, s) + 1):
                denom = FACT[t] * FACT[r - t] * FACT[s - t] * FACT[n - r - s + t]
                tot += ap[n - r - s + t] * bp[r + s - 2 * t] * gp[t] / denom
            val = det_pow * pref * tot
            M[r][s] = M[s][r] = val
    return M


def verify_sector_iv(M_iv, sgn):
    """
    Rigorous mpmath.iv lower bound on Tr(sqrt(M) Z sqrt(M) Z) for symmetric PSD M in M_iv.

    Constructs an exact real matrix F from float64 eigendecomposition of M_mid,
    promotes F to exact zero-width mpmath.iv intervals, and defines S0 = F F^T
    (which is mathematically guaranteed symmetric PSD).
    By the Powers-Stormer inequality (1970):
        ||sqrt(M) - S0||_F^2 <= ||M - S0^2||_1 <= sqrt(d) * ||M - S0^2||_F.
    Since Z is unitary (Z^2 = I):
        |Tr(sqrt(M) Z sqrt(M) Z) - Tr(S0 Z S0 Z)|
            <= (||S0||_F + sqrt(Tr(M))) * ||sqrt(M) - S0||_F.
    """
    d = len(M_iv)
    M_f = np.array([[float(M_iv[i][j].mid) for j in range(d)] for i in range(d)])
    ev, V = np.linalg.eigh(0.5 * (M_f + M_f.T))
    ev = np.maximum(ev, 0.0)
    # Truncate negligible eigenvalues (ev < 1e-13 * max_ev) to accelerate F F^T
    # while keeping ||M - S0^2||_F <= 1e-13.
    max_ev = float(ev[-1]) if d > 0 else 0.0
    if max_ev <= 0.0:
        return mp.iv.mpf(0)
    keep = ev > (1e-13 * max_ev)
    r_eff = int(np.sum(keep))
    F_f = V[:, keep] * (ev[keep] ** 0.25)[None, :]
    F_iv = [[mp.iv.mpf(float(F_f[i, l])) for l in range(r_eff)] for i in range(d)]

    # S0 = F F^T (exact PSD in mpmath.iv)
    S0 = [[None] * d for _ in range(d)]
    for i in range(d):
        Fi = F_iv[i]
        for j in range(i, d):
            Fj = F_iv[j]
            acc = mp.iv.mpf(0)
            for l in range(r_eff):
                acc += Fi[l] * Fj[l]
            S0[i][j] = S0[j][i] = acc

    err_sq = mp.iv.mpf(0)
    s0_frob_sq = mp.iv.mpf(0)
    tr_s0z = mp.iv.mpf(0)
    tr_M = mp.iv.mpf(0)
    for i in range(d):
        tr_M += M_iv[i][i]
        S0i = S0[i]
        si = sgn[i]
        for j in range(i, d):
            val = S0i[j]
            v2 = val * val
            mult_sym = 1 if i == j else 2
            s0_frob_sq += mult_sym * v2
            if si == sgn[j]:
                tr_s0z += mult_sym * v2
            else:
                tr_s0z -= mult_sym * v2
            S0j = S0[j]
            sq_ij = mp.iv.mpf(0)
            for l in range(d):
                sq_ij += S0i[l] * S0j[l]
            diff = M_iv[i][j] - sq_ij
            err_sq += mult_sym * (diff * diff)

    if float(tr_M.a) < 0.0:
        tr_M = mp.iv.mpf([0, tr_M.b])
    err_frob = mp.iv.sqrt(mp.iv.mpf([0, err_sq.b]))
    ps_err = (mp.iv.sqrt(s0_frob_sq) + mp.iv.sqrt(tr_M)) * mp.iv.sqrt(
        mp.iv.sqrt(mp.iv.mpf(d)) * err_frob
    )
    lb = tr_s0z - ps_err
    return lb


def eval_Q_lb_iv(p_iv, c0_iv, c1_iv, qs_iv, ws_iv):
    """Rigorous mpmath.iv lower bound on Q_{1/2}(c0, c1) for our 8-qubit mixture."""
    m = M_INNER
    cache0 = {
        (ms, ks): [spin_j_poly_iv(ms - 2 * ks, c0_iv, q, ms, ks) for q in qs_iv]
        for ms in range(m + 1)
        for ks in range(ms // 2 + 1)
    }
    cache1 = {
        (ms, ks): [spin_j_poly_iv(ms - 2 * ks, c1_iv, q, ms, ks) for q in qs_iv]
        for ms in range(m + 1)
        for ks in range(ms // 2 + 1)
    }

    Q_lb = mp.iv.mpf(0)
    one = mp.iv.mpf(1)
    for k in range(m + 1):
        m0 = m - k
        m1 = k
        pk = mp.iv.mpf(COMB[m][k]) * (p_iv ** k) * ((one - p_iv) ** m0)
        # Every sector contributes >= 0; dropping k with pk < 1e-6 is a valid lower bound.
        if float(pk.b) < 1e-6:
            continue
        for k0 in range(m0 // 2 + 1):
            j0_2 = m0 - 2 * k0
            mu0 = mp.iv.mpf(COMB[m0][k0] * (j0_2 + 1)) / (m0 - k0 + 1)
            d0 = j0_2 + 1
            sgn0 = [1 if i % 2 == 0 else -1 for i in range(d0)]
            for k1 in range(m1 // 2 + 1):
                j1_2 = m1 - 2 * k1
                mu1 = mp.iv.mpf(COMB[m1][k1] * (j1_2 + 1)) / (m1 - k1 + 1)
                d1 = j1_2 + 1
                sgn1 = [1 if i % 2 == 0 else -1 for i in range(d1)]
                d = d0 * d1
                M0 = [[mp.iv.mpf(0)] * d for _ in range(d)]
                for t_idx in range(len(qs_iv)):
                    wt = ws_iv[t_idx]
                    A0 = cache0[(m0, k0)][t_idx]
                    A1 = cache1[(m1, k1)][t_idx]
                    for i0 in range(d0):
                        for j0 in range(d0):
                            a0 = wt * A0[i0][j0]
                            for i1 in range(d1):
                                row = M0[i0 * d1 + i1]
                                for j1 in range(d1):
                                    row[j0 * d1 + j1] += a0 * A1[i1][j1]
                sgn = [s0 * s1 for s0 in sgn0 for s1 in sgn1]
                sec_lb = verify_sector_iv(M0, sgn)
                if float(sec_lb.a) > 0.0:
                    Q_lb += (pk * mu0 * mu1) * sec_lb
    return Q_lb


def eval_Z_bob_iv(p_iv, qs_iv, ws_iv):
    m = M_INNER
    one = mp.iv.mpf(1)
    b0 = [mp.iv.mpf(0)] * (m + 1)
    b1 = [mp.iv.mpf(0)] * (m + 1)
    for q_iv, w_iv in zip(qs_iv, ws_iv):
        pe = p_iv * (one - q_iv) + (one - p_iv) * q_iv
        for u in range(m + 1):
            cu = mp.iv.mpf(COMB[m][u])
            b0[u] += w_iv * cu * (pe ** u) * ((one - pe) ** (m - u))
            b1[u] += w_iv * cu * ((one - pe) ** u) * (pe ** (m - u))
    Z_bob = mp.iv.mpf(0)
    for u in range(m + 1):
        Z_bob += mp.iv.sqrt(b0[u] * b1[u])
    return Z_bob


def certify_lower_bound():
    t0 = time.time()
    mp.iv.dps = 20
    p_f = P_LO_NUM / P_LO_DEN
    ws_f = [a / b for a, b in W_RATS]
    qs_f = [a / b for a, b in Q_RATS]

    # Step 1: Build greedy partition of [0, p/2] in float64 (certified in mpmath.iv below)
    pts_int, DEN_Y = build_greedy_partition_f64(p_f, qs_f, ws_f, margin=2.0e-7)
    n_sub = len(pts_int) - 1
    sys.stderr.write(
        f"[LB] Greedy partition of [0, p/2] has {n_sub} subintervals (+1 for [p/2, p]). "
        f"Building time: {time.time() - t0:.2f}s\n"
    )

    # Verify exact partition coverage of [0, p/2]
    assert pts_int[0] == 0
    assert pts_int[-1] * (2 * P_LO_DEN) == P_LO_NUM * DEN_Y
    for i in range(n_sub):
        assert pts_int[i] < pts_int[i + 1]

    # Step 2: Rigorous mpmath.iv evaluation of Z_Bob
    p_iv = mp.iv.mpf(P_LO_NUM) / mp.iv.mpf(P_LO_DEN)
    one = mp.iv.mpf(1)
    ws_iv = [mp.iv.mpf(a) / mp.iv.mpf(b) for a, b in W_RATS]
    qs_iv = [mp.iv.mpf(a) / mp.iv.mpf(b) for a, b in Q_RATS]
    assert float((sum(ws_iv) - one).a) <= 0.0 and float((sum(ws_iv) - one).b) >= 0.0

    Z_iv = eval_Z_bob_iv(p_iv, qs_iv, ws_iv)
    Z_ub = Z_iv.b
    sys.stderr.write(f"[LB] Z_Bob upper bound = {mp.nstr(Z_ub, 15)}\n")

    # Step 3: Verify [p/2, p] via single point y = p/2 (where c0 = (1-2p)/(1-p), c1 = 0)
    c0_half = (one - 2 * p_iv) / (one - p_iv)
    Q_half = eval_Q_lb_iv(p_iv, c0_half, mp.iv.mpf(0), qs_iv, ws_iv)
    min_gap = Q_half.a - Z_ub
    min_Q = Q_half.a
    assert float(min_gap) > 0.0, f"Failed on [p/2, p]: gap = {min_gap}"
    sys.stderr.write(f"[LB] [p/2, p] certified: gap >= {mp.nstr(min_gap, 6)}\n")

    # Step 4: Verify every subinterval [y_i, y_{i+1}] subset [0, p/2] via CPTP monotonicity
    for i in range(n_sub):
        # Compute c0(y_lo) = (1 - 3p + 2 y_lo)/(1 - p) and c1(y_hi) = (p - 2 y_hi)/p
        # from exact integer numerators/denominators so c1(p/2) == 0 exactly.
        c0_num = (P_LO_DEN - 3 * P_LO_NUM) * DEN_Y + 2 * P_LO_DEN * pts_int[i]
        c0_den = (P_LO_DEN - P_LO_NUM) * DEN_Y
        c1_num = P_LO_NUM * DEN_Y - 2 * P_LO_DEN * pts_int[i + 1]
        c1_den = P_LO_NUM * DEN_Y
        assert c0_num >= 0 and c1_num >= 0
        c0_iv = mp.iv.mpf(c0_num) / mp.iv.mpf(c0_den)
        c1_iv = mp.iv.mpf(0) if c1_num == 0 else (mp.iv.mpf(c1_num) / mp.iv.mpf(c1_den))
        assert float(c0_iv.a) >= 0.0 and float(c1_iv.a) >= 0.0
        Q_iv = eval_Q_lb_iv(p_iv, c0_iv, c1_iv, qs_iv, ws_iv)
        gap = Q_iv.a - Z_ub
        assert float(gap) > 0.0, (
            f"Failed on subinterval {i} [{pts_int[i]}/{DEN_Y}, {pts_int[i+1]}/{DEN_Y}]: "
            f"Q_lb={Q_iv.a}, Z_ub={Z_ub}"
        )
        if float(gap) < float(min_gap):
            min_gap = gap
        if float(Q_iv.a) < float(min_Q):
            min_Q = Q_iv.a
        if (i + 1) % 20 == 0 or i + 1 == n_sub:
            sys.stderr.write(
                f"[LB] Verified {i + 1}/{n_sub} subintervals (min gap = {mp.nstr(min_gap, 6)}, "
                f"elapsed = {time.time() - t0:.1f}s)\n"
            )

    # Step 5: Compute an explicit uniform finite M_0 certifying r(p) > 0 for ALL y in [0, p]
    # Using uniform sigma_L^2 <= 32 / (e^2 * Q_min):
    #   M_0 * ln(Q_min / Z_ub) > (1/2) * sigma_bar * sqrt(M_0) + ln(2).
    Q_min_iv = mp.iv.mpf(min_Q)
    Z_ub_iv = mp.iv.mpf(Z_ub)
    delta_iv = mp.iv.log(Q_min_iv / Z_ub_iv)
    assert float(delta_iv.a) > 0.0
    sigma_bar_iv = mp.iv.sqrt(mp.iv.mpf(32) / (mp.iv.exp(2) * Q_min_iv))
    # Explicit integer M_0:
    d_lo = float(delta_iv.a)
    s_hi = float(sigma_bar_iv.b)
    ln2_hi = float(mp.iv.log(2).b)
    root_M = (s_hi + math.sqrt(s_hi * s_hi + 16.0 * ln2_hi * d_lo)) / (4.0 * d_lo)
    M0 = int(math.ceil((root_M + 1.0) ** 2))
    # Rigorously verify M0 in mpmath.iv!
    M0_iv = mp.iv.mpf(M0)
    margin_M0 = M0_iv * delta_iv - mp.iv.mpf("0.5") * sigma_bar_iv * mp.iv.sqrt(M0_iv) - mp.iv.log(2)
    assert float(margin_M0.a) > 0.0, f"M0 certification failed: {margin_M0}"
    sys.stderr.write(
        f"[LB] CERTIFIED p* >= {P_LO_NUM}/{P_LO_DEN} with uniform min_gap >= {mp.nstr(min_gap, 6)}, "
        f"explicit finite outer repetition M_0 = {M0} (total n = {M_INNER * M0}), "
        f"exponent margin = {mp.nstr(margin_M0.a, 6)} ({time.time() - t0:.2f}s)\n"
    )


# ---------------------------------------------------------------------------
# Rigorous mpmath.iv certification of the upper bound p* <= 146446609407/1000000000000
# via explicit 3-qubit symmetric extension rho_{A B1 B2}
# ---------------------------------------------------------------------------
def certify_upper_bound():
    mp.iv.dps = 30
    s2 = mp.iv.sqrt(2)

    def conj_iv(z):
        return mp.iv.mpc(z.real, -z.imag)

    def apply_3q(vec, U0, U1, U2):
        out = [mp.iv.mpc(0)] * 8
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    val = vec[a * 4 + b * 2 + c]
                    if val == 0:
                        continue
                    for a2 in range(2):
                        for b2 in range(2):
                            for c2 in range(2):
                                out[a2 * 4 + b2 * 2 + c2] += U0[a2][a] * U1[b2][b] * U2[c2][c] * val
        return out

    # Phase-covariant X-Y cloner rotated into the X-Z plane by U^* x U x U with U = R_X(pi/2)
    U = [[mp.iv.mpc(1) / s2, mp.iv.mpc(0, -1) / s2], [mp.iv.mpc(0, -1) / s2, mp.iv.mpc(1) / s2]]
    Uc = [[mp.iv.mpc(1) / s2, mp.iv.mpc(0, 1) / s2], [mp.iv.mpc(0, 1) / s2, mp.iv.mpc(1) / s2]]

    v0 = [mp.iv.mpc(0)] * 8
    v0[0] = mp.iv.mpc("0.5")
    v0[5] = mp.iv.mpc(1) / (2 * s2)
    v0[6] = mp.iv.mpc(1) / (2 * s2)

    v1 = [mp.iv.mpc(0)] * 8
    v1[7] = mp.iv.mpc("0.5")
    v1[1] = mp.iv.mpc(1) / (2 * s2)
    v1[2] = mp.iv.mpc(1) / (2 * s2)

    c0 = apply_3q(v0, Uc, U, U)
    c1 = apply_3q(v1, Uc, U, U)

    # rho_{A B1 B2} = |c0><c0| + |c1><c1| is PSD Hermitian by construction!
    rho = [[c0[i] * conj_iv(c0[j]) + c1[i] * conj_iv(c1[j]) for j in range(8)] for i in range(8)]

    # 1. Verify trace == 1
    tr = sum(rho[i][i].real for i in range(8))
    assert float(tr.a) <= 1.0 <= float(tr.b) and float(abs(tr - 1).b) < 1e-25

    # 2. Verify B1 <-> B2 exchange symmetry: SWAP_{B1 B2} rho SWAP_{B1 B2} == rho
    for a in range(2):
        for b in range(2):
            for c in range(2):
                i1 = a * 4 + b * 2 + c
                i2 = a * 4 + c * 2 + b
                for a2 in range(2):
                    for b2 in range(2):
                        for c2 in range(2):
                            j1 = a2 * 4 + b2 * 2 + c2
                            j2 = a2 * 4 + c2 * 2 + b2
                            diff = rho[i1][j1] - rho[i2][j2]
                            assert float(diff.real.a) <= 0.0 <= float(diff.real.b)
                            assert float(diff.imag.a) <= 0.0 <= float(diff.imag.b)

    # 3. Compute reduced state rho_{A B1} = Tr_{B2}(rho_{A B1 B2}) and check Bell-diagonal weights
    rho_AB = [
        [
            rho[a * 4 + b * 2 + 0][a2 * 4 + b2 * 2 + 0]
            + rho[a * 4 + b * 2 + 1][a2 * 4 + b2 * 2 + 1]
            for a2 in range(2)
            for b2 in range(2)
        ]
        for a in range(2)
        for b in range(2)
    ]
    B = [
        [1 / s2, 0, 0, 1 / s2],
        [0, 1 / s2, 1 / s2, 0],
        [0, 1 / s2, -1 / s2, 0],
        [1 / s2, 0, 0, -1 / s2],
    ]
    Bell = [
        [sum(B[k][i] * rho_AB[k][l] * B[l][j] for k in range(4) for l in range(4)) for j in range(4)]
        for i in range(4)
    ]
    for i in range(4):
        for j in range(4):
            if i != j:
                assert float(Bell[i][j].real.a) <= 0.0 <= float(Bell[i][j].real.b)
                assert float(Bell[i][j].imag.a) <= 0.0 <= float(Bell[i][j].imag.b)
            else:
                assert float(Bell[i][i].imag.a) <= 0.0 <= float(Bell[i][i].imag.b)

    qI, qX, qY, qZ = [Bell[i][i].real for i in range(4)]
    for qv in (qI, qX, qY, qZ):
        assert float(qv.a) > 0.0

    # Verify exact algebraic identities qX = qZ = 1/8, qY = (3 - 2*sqrt(2))/8, p_clone = (2 - sqrt(2))/4
    p_clone = (mp.iv.mpf(2) - s2) / mp.iv.mpf(4)
    p_Z = qX + qY
    p_X = qZ + qY
    assert float((p_Z - p_clone).a) <= 0.0 <= float((p_Z - p_clone).b)
    assert float((p_X - p_clone).a) <= 0.0 <= float((p_X - p_clone).b)

    # Verify strict inequality (2 - sqrt(2))/4 < u = 146446609407/1000000000000
    u_iv = mp.iv.mpf(P_HI_NUM) / mp.iv.mpf(P_HI_DEN)
    assert float(p_Z.b) < float(u_iv.a) and float(p_X.b) < float(u_iv.a)
    # Also exact integer check: (2 - sqrt(2))/4 < u  <==>  2 - 4u < sqrt(2)  <==>  (2 - 4u)^2 < 2
    lhs_int = (2 * P_HI_DEN - 4 * P_HI_NUM) ** 2
    rhs_int = 2 * (P_HI_DEN ** 2)
    assert 2 * P_HI_DEN - 4 * P_HI_NUM > 0 and lhs_int < rhs_int

    sys.stderr.write(
        f"[UB] CERTIFIED p* <= (2-sqrt(2))/4 = {mp.nstr(p_clone.mid, 12)} < {P_HI_NUM}/{P_HI_DEN} "
        f"via explicit 8x8 symmetric extension (and convex mix with I_8/8 for all p in [u, 1/2]).\n"
    )


def main():
    certify_lower_bound()
    certify_upper_bound()
    print(json.dumps({"interval": [f"{P_LO_NUM}/{P_LO_DEN}", f"{P_HI_NUM}/{P_HI_DEN}"]}))


if __name__ == "__main__":
    main()
