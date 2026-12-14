# Modified by 7fff-zip from Ajaypal260 https://github.com/lefttosolve2/open-math-agents/pull/283861 (Apache-2.0). Tighten the final Collatz comparison.
# Apache-2.0. The quadrature below adapts MoistGavin #267653 (notices retained).
# New first-return residual test, vectorized history construction, three
# selective levels after depth twelve and an exact q = 23/2 comparison.
# From the earlier verifier:
# Apache-2.0. Lower-bound code adapted from theopavlove, #257069,
# rough93, #250435 and laurilehtinen, #234132. See README.md.
# New suffix rule, compact graph, numerical guard bands and final verification.
import json
import math
import sys
import time
from fractions import Fraction

import os

os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'

import mpmath as mp
import numpy as np

# =============================================================================
# Lattice direction tables (0=+x, 1=-x, 2=+y, 3=-y, 4=+z, 5=-z)
# =============================================================================
DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
DX_I8 = np.array([1, -1, 0, 0, 0, 0], dtype=np.int8)
DY_I8 = np.array([0, 0, 1, -1, 0, 0], dtype=np.int8)
DZ_I8 = np.array([0, 0, 0, 0, 1, -1], dtype=np.int8)
OPP = (1, 0, 3, 2, 5, 4)

# IEEE-754 binary64 unit roundoff u = 2^-53
U_F64 = 2.0 ** -53


def gamma_f64(n):
    """Upper bound for gamma_n with four extra operations."""
    nu = (n+4) * U_F64
    return (nu / (1.0 - nu)) * (1.0 + 64.0 * U_F64)


def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


# =============================================================================
# PART 2: RIGOROUS `mpmath.iv` 1D-SCHWINGER TURN-WEIGHTED GREEN'S FUNCTION
# =============================================================================
def gl6_nodes_weights_iv():
    """Certify 6-point Gauss-Legendre nodes & weights on [-1, 1] in mpmath.iv via IVT."""
    def P6(x):
        x2 = x * x
        return (((231 * x2 - 315) * x2 + 105) * x2 - 5) / 16
    def P6p(x):
        x2 = x * x
        return (((693 * x2 - 630) * x2 + 105) * x) / 8

    guesses = [mp.mpf("0.2386191860831969"), mp.mpf("0.6612093864662645"), mp.mpf("0.9324695142031520")]
    pairs = []
    for g in guesses:
        x = g
        for _ in range(10):
            x = x - P6(x) / P6p(x)
        den = 1 << 108
        mid = int(x * den)
        lo, hi = mid-3, mid+3
        assert 0 < lo < hi < den
        assert P6(Fraction(lo, den))*P6(Fraction(hi, den)) < 0
        assert not pairs or mp.iv.mpf(lo)/den > pairs[-1][0]
        xiv = mp.iv.mpf([lo, hi])/den
        p6p = P6p(xiv)
        wiv = mp.iv.mpf(2) / ((1 - xiv * xiv) * p6p * p6p)
        pairs.append((-xiv, wiv))
        pairs.append((xiv, wiv))
    pairs.sort(key=lambda p: float(p[0].mid))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def iv_to_f64_mid_rad(iv_val):
    """Convert mpmath.iv scalar to float64 (mid, rad) guaranteed to enclose [iv_val.a, iv_val.b]."""
    lo = math.nextafter(float(iv_val.a), -math.inf)
    hi = math.nextafter(float(iv_val.b), math.inf)
    mid = 0.5 * (lo + hi)
    rad = max(hi - mid, mid - lo) * (1.0 + 64.0 * U_F64)
    return mid, rad


def iv_mat_to_f64_mid_rad(mat_iv):
    """Convert 2D list of mpmath.iv intervals to float64 arrays (M_mid, M_rad) enclosing every entry."""
    nr = len(mat_iv)
    nc = len(mat_iv[0])
    M_mid = np.empty((nr, nc), dtype=np.float64)
    M_rad = np.empty((nr, nc), dtype=np.float64)
    for i in range(nr):
        row = mat_iv[i]
        for j in range(nc):
            m, r = iv_to_f64_mid_rad(row[j])
            M_mid[i, j] = m
            M_rad[i, j] = r
    return M_mid, M_rad


def mm_mid_rad(A_m, A_r, B_m, B_r):
    """Outward-rounded matrix product A @ B in midpoint-radius form (Higham Theorem 3.1)."""
    k = A_m.shape[1]
    gk = gamma_f64(k + 2)
    C_m = A_m @ B_m
    absA = np.abs(A_m)
    absB = np.abs(B_m)
    # Exact upper bound on |A B - fl(A_m B_m)|:
    err = gk * (absA @ absB) + (absA @ B_r) + (A_r @ absB) + (A_r @ B_r)
    C_r = err * (1.0 + 8.0 * gk)
    return C_m, C_r


def certify_turn_green_arrays(bs_frac, max_c=23):
    """Certify Y_mid, Y_rad, X_mid, X_rad of shape (2S+1, 2S+1, 2S+1, 6, 6) for all |x|_1 <= max_c
    using mpmath.iv 1D-Schwinger quadrature + explicit analytic remainder bounds!
    """
    t0 = time.time()
    mp.mp.dps = 38
    mp.iv.dps = 38

    bs = mp.iv.mpf(bs_frac.numerator) / mp.iv.mpf(bs_frac.denominator)
    bt = (1 - bs) / 4
    d = bs - bt
    c0 = 1 + d * d - bt * bt
    pi_iv = +mp.iv.pi
    U0 = mp.iv.mpf(64)
    M_rng = max_c + 2  # R(x) needed up to |x_i| <= max_c + 2 for X(x + d1 + d2)
    ms = list(range(-M_rng, M_rng + 1))
    n_m = len(ms)

    gl_x, gl_w = gl6_nodes_weights_iv()
    f6 = mp.iv.mpf(720)
    f12 = mp.iv.mpf(479001600)
    C_gl6_deriv = (f6 ** 4) / (13 * (f12 ** 3))
    C_gl6_cauchy = (f6 ** 4) / (13 * (f12 ** 2))
    M_r_real = (1 + bs) / (c0 - 2 * abs(d))
    Phi_max = (2 * (1 + bs)) / (c0 - 2 * abs(d))

    # -------------------------------------------------------------------------
    # A. Certify analytic strip error for N_k = 128 periodic trapezoidal rule
    # -------------------------------------------------------------------------
    N_k = 128
    eta = mp.iv.mpf("0.40")
    e_p = mp.iv.exp(eta); e_m = mp.iv.exp(-eta)
    ch_eta = (e_p + e_m) / 2; sh_eta = (e_p - e_m) / 2
    max_abs_rp = mp.iv.mpf(0)
    max_neg_re_phi = mp.iv.mpf(0)
    max_h0_pp = mp.iv.mpf(0)
    max_h0_pm = mp.iv.mpf(0)
    for j in range(32):
        xr = mp.iv.mpf([j, j + 1]) * pi_iv / 32
        cx = mp.iv.cos(xr); sx = mp.iv.sin(xr)
        cos_re = cx * ch_eta; cos_im = -sx * sh_eta
        det_re = c0 - 2 * d * cos_re
        det_im = -2 * d * cos_im
        det_abs2 = det_re ** 2 + det_im ** 2
        assert float(det_abs2.a) > 0.5
        sdet = mp.iv.sqrt(det_abs2)
        abs_rp = (e_p + bs) / sdet
        if abs_rp.b > max_abs_rp.b: max_abs_rp = abs_rp
        abs_h0pp = (e_p + abs(d)) / sdet
        if abs_h0pp.b > max_h0_pp.b: max_h0_pp = abs_h0pp
        abs_h0pm = bt / sdet
        if abs_h0pm.b > max_h0_pm.b: max_h0_pm = abs_h0pm
        re_phi = ((1 + bs) / 3) * ((1 - cos_re) * det_re + (-cos_im) * det_im) / det_abs2
        if (-re_phi).b > max_neg_re_phi.b: max_neg_re_phi = -re_phi

    exp_m_eta = mp.iv.exp(M_rng * eta)
    strip_fac = mp.iv.mpf(2) / (mp.iv.exp(N_k * eta) - 1)
    exp_u_strip = mp.iv.exp(U0 * mp.iv.mpf([0, max(0, max_neg_re_phi.b)]))
    err_k_F0 = float((strip_fac * exp_m_eta * exp_u_strip).b) * (1.0 + 1e-12)
    err_k_Fp = float((strip_fac * exp_m_eta * exp_u_strip * max_abs_rp).b) * (1.0 + 1e-12)
    err_k_Fpp = float((strip_fac * exp_m_eta * exp_u_strip * max_abs_rp * max_abs_rp).b) * (1.0 + 1e-12)
    err_H0_pp = float((strip_fac * exp_m_eta * max_h0_pp).b) * (1.0 + 1e-12)
    err_H0_pm = float((strip_fac * exp_m_eta * max_h0_pm).b) * (1.0 + 1e-12)

    # -------------------------------------------------------------------------
    # B. Regime 1 (u in [0, 64]): P_u = 144 panels of 6-pt GL (864 u-nodes)
    # -------------------------------------------------------------------------
    P_u = 144
    h_u = U0 / P_u
    err_u_gl6 = float((P_u * C_gl6_deriv * (h_u ** 13) * (Phi_max ** 12) * (M_r_real ** 2)).b) * (1.0 + 1e-12)
    u1_iv = []
    du1_iv = []
    for p in range(P_u):
        a_p = p * h_u
        mid_p = a_p + h_u / 2
        half_p = h_u / 2
        for gx, gw in zip(gl_x, gl_w):
            u1_iv.append(mid_p + half_p * gx)
            du1_iv.append(half_p * gw)

    ks_iv = [2 * pi_iv * j / N_k for j in range(N_k)]
    cosk_iv = [mp.iv.cos(k) for k in ks_iv]
    sink_iv = [mp.iv.sin(k) for k in ks_iv]
    detk_iv = [c0 - 2 * d * ck for ck in cosk_iv]
    phik_iv = [((1 + bs) / 3) * (1 - ck) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    rp_re_iv = [(ck - bs) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    rp_im_iv = [sk / dk for sk, dk in zip(sink_iv, detk_iv)]
    rpp_re_iv = [rr * rr - ri * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]
    rpp_im_iv = [2 * rr * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]
    rpm_re_iv = [rr * rr + ri * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]

    C_km_iv = [[None] * n_m for _ in range(N_k)]
    S_km_iv = [[None] * n_m for _ in range(N_k)]
    for j in range(N_k):
        kj = ks_iv[j]
        for mi, m in enumerate(ms):
            C_km_iv[j][mi] = mp.iv.cos(m * kj) / N_k
            S_km_iv[j][mi] = mp.iv.sin(m * kj) / N_k
    C_km_m, C_km_r = iv_mat_to_f64_mid_rad(C_km_iv)
    S_km_m, S_km_r = iv_mat_to_f64_mid_rad(S_km_iv)

    h0pp_re_iv = [(ck - d) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    h0pp_im_iv = [sk / dk for sk, dk in zip(sink_iv, detk_iv)]
    h0pm_re_iv = [-bt / dk for dk in detk_iv]
    H0_pp_m = np.empty(n_m); H0_pp_r = np.empty(n_m)
    H0_pm_m = np.empty(n_m); H0_pm_r = np.empty(n_m)
    for mi in range(n_m):
        s_pp = mp.iv.mpf(0); s_pm = mp.iv.mpf(0)
        for j in range(N_k):
            # Re[(h0pp_re + i h0pp_im)*(cos(mk) - i sin(mk))] = h0pp_re*cos + h0pp_im*sin
            s_pp += h0pp_re_iv[j] * C_km_iv[j][mi] + h0pp_im_iv[j] * S_km_iv[j][mi]
            s_pm += h0pm_re_iv[j] * C_km_iv[j][mi]
        mm, rr = iv_to_f64_mid_rad(s_pp)
        H0_pp_m[mi] = mm; H0_pp_r[mi] = rr + err_H0_pp
        mm, rr = iv_to_f64_mid_rad(s_pm)
        H0_pm_m[mi] = mm; H0_pm_r[mi] = rr + err_H0_pm

    nu1 = len(u1_iv)
    W_m = np.empty((nu1, N_k), dtype=np.float64)
    W_r = np.empty((nu1, N_k), dtype=np.float64)
    for ui in range(nu1):
        uv = u1_iv[ui]
        for j in range(N_k // 2 + 1):
            ev = mp.iv.exp(-uv * phik_iv[j])
            mm, rr = iv_to_f64_mid_rad(ev)
            W_m[ui, j] = mm; W_r[ui, j] = rr
            if 0 < j < N_k // 2:
                W_m[ui, N_k - j] = mm; W_r[ui, N_k - j] = rr

    # Convert rp, rpp, rpm arrays to float64 (mid, rad)
    def vec_iv_to_mr(vl):
        vm = np.empty(len(vl)); vr = np.empty(len(vl))
        for i, v in enumerate(vl): vm[i], vr[i] = iv_to_f64_mid_rad(v)
        return vm, vr

    rp_re_m, rp_re_r = vec_iv_to_mr(rp_re_iv)
    rp_im_m, rp_im_r = vec_iv_to_mr(rp_im_iv)
    rpp_re_m, rpp_re_r = vec_iv_to_mr(rpp_re_iv)
    rpp_im_m, rpp_im_r = vec_iv_to_mr(rpp_im_iv)
    rpm_re_m, rpm_re_r = vec_iv_to_mr(rpm_re_iv)

    def scale_cols_mr(Am, Ar, vm, vr):
        cm = Am * vm[None, :]
        cr = (np.abs(Am) * vr[None, :] + Ar * np.abs(vm)[None, :] + Ar * vr[None, :] + U_F64 * np.abs(cm)) * (1.0 + 64.0 * U_F64)
        return cm, cr

    def add_mr(Am, Ar, Bm, Br):
        cm = Am + Bm
        cr = (Ar + Br + U_F64 * np.abs(cm)) * (1.0 + 64.0 * U_F64)
        return cm, cr

    F0_1m, F0_1r = mm_mid_rad(W_m, W_r, C_km_m, C_km_r)
    F0_1r += err_k_F0

    a_m, a_r = scale_cols_mr(W_m, W_r, rp_re_m, rp_re_r)
    b_m, b_r = scale_cols_mr(W_m, W_r, rp_im_m, rp_im_r)
    t1m, t1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    t2m, t2r = mm_mid_rad(b_m, b_r, S_km_m, S_km_r)
    Fp_1m, Fp_1r = add_mr(t1m, t1r, t2m, t2r)
    Fp_1r += err_k_Fp

    a_m, a_r = scale_cols_mr(W_m, W_r, rpp_re_m, rpp_re_r)
    b_m, b_r = scale_cols_mr(W_m, W_r, rpp_im_m, rpp_im_r)
    t1m, t1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    t2m, t2r = mm_mid_rad(b_m, b_r, S_km_m, S_km_r)
    Fpp_1m, Fpp_1r = add_mr(t1m, t1r, t2m, t2r)
    Fpp_1r += err_k_Fpp

    a_m, a_r = scale_cols_mr(W_m, W_r, rpm_re_m, rpm_re_r)
    Fpm_1m, Fpm_1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    Fpm_1r += err_k_Fpp

    du1_m, du1_r = vec_iv_to_mr(du1_iv)

    # -------------------------------------------------------------------------
    # C. Regime 2 (u in [64, inf) -> y in [0, 1], s in [-pi, pi]):
    # -------------------------------------------------------------------------
    # 1) Analytic |s| in [pi, pi/y] tail bound:
    kappa = (2 * (1 + bs)) / (3 * pi_iv * pi_iv * (c0 + 2 * abs(d)))
    tail_s_F0 = float((mp.iv.exp(-U0 * kappa * pi_iv * pi_iv) / (2 * pi_iv * U0 * kappa * pi_iv)).b) * (1.0 + 1e-12)
    tail_s_Fp = tail_s_F0 * float(M_r_real.b)
    tail_s_Fpp = tail_s_F0 * float((M_r_real * M_r_real).b)

    def complex_sinc_box(zr, zi):
        z2r = zr ** 2 - zi ** 2
        z2i = 2 * zr * zi
        pr = mp.iv.mpf(1); pi_ = mp.iv.mpf(0)
        sr = mp.iv.mpf(1); si_ = mp.iv.mpf(0)
        fact = mp.iv.mpf(1)
        for k in range(1, 10):
            npr = -(pr * z2r - pi_ * z2i)
            npi = -(pr * z2i + pi_ * z2r)
            pr, pi_ = npr, npi
            fact *= (2 * k) * (2 * k + 1)
            sr += pr / fact
            si_ += pi_ / fact
        abs_zr = max(abs(zr.a), abs(zr.b))
        abs_zi = max(abs(zi.a), abs(zi.b))
        abs_z = mp.iv.sqrt(mp.iv.mpf(abs_zr) ** 2 + mp.iv.mpf(abs_zi) ** 2)
        rem_b = (abs_z ** 20) * mp.iv.exp(abs_z) / mp.factorial(21)
        rem_iv = mp.iv.mpf([-rem_b.b, rem_b.b])
        return sr + rem_iv, si_ + rem_iv

    def bound_Ftilde_complex_box(yr_box, yi_box, sr_box, si_box):
        """Rigorous upper bound on |g(y*s) * e^{-i m y s} * e^{-(U0/y^2)*phi(y*s)}| over complex box."""
        kr = yr_box * sr_box - yi_box * si_box
        ki = yr_box * si_box + yi_box * sr_box
        scr, sci = complex_sinc_box(kr / 2, ki / 2)
        sc2r = scr ** 2 - sci ** 2
        sc2i = 2 * scr * sci
        s2r = sr_box ** 2 - si_box ** 2
        s2i = 2 * sr_box * si_box
        fac = U0 * (1 + bs) / 6
        nr = fac * (s2r * sc2r - s2i * sc2i)
        ni = fac * (s2r * sc2i + s2i * sc2r)
        ekp = mp.iv.exp(ki); ekm = mp.iv.exp(-ki)
        chk = (ekp + ekm) / 2; shk = (ekp - ekm) / 2
        cos_kr = mp.iv.cos(kr) * chk
        cos_ki = -mp.iv.sin(kr) * shk
        dr = c0 - 2 * d * cos_kr
        di_ = -2 * d * cos_ki
        dabs2 = dr ** 2 + di_ ** 2
        assert float(dabs2.a) > 0.3, f"det too close to 0: {dabs2}"
        # Re(num / det)
        re_exp_arg = -(nr * dr + ni * di_) / dabs2
        # |e^{-i m k}| <= exp(M_rng * |ki|)
        max_abs_ki = max(abs(ki.a), abs(ki.b))
        exp_bnd = mp.iv.exp(re_exp_arg + M_rng * max_abs_ki)
        # |r_+(k)| <= (exp(|ki|) + bs) / sqrt(dabs2)
        abs_rp = (mp.iv.exp(max_abs_ki) + bs) / mp.iv.sqrt(dabs2)
        return float(exp_bnd.b)*(1+1e-12), float(abs_rp.b)*(1+1e-12)

    # Bound M_{R_s} for real y in [0, 1] and s in [-pi - R_s, pi + R_s] x [-R_s, R_s]:
    R_s = mp.iv.mpf("0.45")
    P_s = 80
    h_s = 2 * pi_iv / P_s
    M_s_0 = 0.0; M_s_p = 0.0; M_s_pp = 0.0
    for jy in range(8):
        yr_b = mp.iv.mpf([jy, jy + 1]) / 8
        for js in range(16):
            sr_b = -pi_iv - R_s + mp.iv.mpf([js, js + 1]) * (2 * pi_iv + 2 * R_s) / 16
            si_b = mp.iv.mpf([-R_s.b, R_s.b])
            eb, rpb = bound_Ftilde_complex_box(yr_b, mp.iv.mpf(0), sr_b, si_b)
            if eb > M_s_0: M_s_0 = eb
            if eb * rpb > M_s_p: M_s_p = eb * rpb
            if eb * rpb * rpb > M_s_pp: M_s_pp = eb * rpb * rpb
    fac_s_gl6 = float((P_s * C_gl6_cauchy * (h_s ** 13) / (R_s ** 12) / (2 * pi_iv)).b)
    fac_s_gl6 *= 1+1e-12
    err_s_F0 = fac_s_gl6 * M_s_0 + tail_s_F0
    err_s_Fp = fac_s_gl6 * M_s_p + tail_s_Fp
    err_s_Fpp = fac_s_gl6 * M_s_pp + tail_s_Fpp

    # Bound M_{R_y} for real s in [-pi, pi] and complex y in [-R_y, 1 + R_y] x [-R_y, R_y]:
    R_y = mp.iv.mpf("0.25")
    P_y = 32
    h_y = mp.iv.mpf(1) / P_y
    M_y_0 = 0.0; M_y_pp = 0.0
    for jyr in range(12):
        yr_b = -R_y + mp.iv.mpf([jyr, jyr + 1]) * (1 + 2 * R_y) / 12
        for jyi in range(4):
            yi_b = -R_y + mp.iv.mpf([jyi, jyi + 1]) * (2 * R_y) / 4
            acc0 = 0.0; acc2 = 0.0
            for js in range(16):
                sr_b = -pi_iv + mp.iv.mpf([js, js + 1]) * (2 * pi_iv) / 16
                eb, rpb = bound_Ftilde_complex_box(yr_b, yi_b, sr_b, mp.iv.mpf(0))
                acc0 += eb / 16.0
                acc2 += eb * rpb * rpb / 16.0
            if acc0 > M_y_0: M_y_0 = acc0
            if acc2 > M_y_pp: M_y_pp = acc2
    err_y_gl6 = float((2 * U0 * P_y * C_gl6_cauchy * (h_y ** 13) / (R_y ** 12)).b) * (M_y_0 * M_y_0 * M_y_pp) * (1.0 + 1e-12)

    y2_iv = []; dy2_iv = []
    for p in range(P_y):
        mid_p = (p + mp.iv.mpf("0.5")) * h_y
        half_p = h_y / 2
        for gx, gw in zip(gl_x, gl_w):
            y2_iv.append(mid_p + half_p * gx)
            dy2_iv.append(2 * U0 * half_p * gw)  # includes the 2*U0 prefactor!
    s2_iv = []; ds2_iv = []
    h_s_pos = pi_iv / (P_s // 2)
    for p in range(P_s // 2):
        mid_p = (p + mp.iv.mpf("0.5")) * h_s_pos
        half_p = h_s_pos / 2
        for gx, gw in zip(gl_x, gl_w):
            s2_iv.append(mid_p + half_p * gx)
            ds2_iv.append(2 * half_p * gw / (2 * pi_iv))  # factor 2 for [-pi,0] + [0,pi], divided by 2*pi!

    ny2 = len(y2_iv)
    ns2 = len(s2_iv)
    F0_2m = np.empty((ny2, n_m)); F0_2r = np.empty((ny2, n_m))
    Fp_2m = np.empty((ny2, n_m)); Fp_2r = np.empty((ny2, n_m))
    Fpp_2m = np.empty((ny2, n_m)); Fpp_2r = np.empty((ny2, n_m))
    Fpm_2m = np.empty((ny2, n_m)); Fpm_2r = np.empty((ny2, n_m))

    ds2_m, ds2_r = vec_iv_to_mr(ds2_iv)
    for yi in range(ny2):
        yv = y2_iv[yi]
        u_eff = U0 / (yv * yv)
        w0_m = np.empty((1, ns2)); w0_r = np.empty((1, ns2))
        wp_re_m = np.empty((1, ns2)); wp_re_r = np.empty((1, ns2))
        wp_im_m = np.empty((1, ns2)); wp_im_r = np.empty((1, ns2))
        wpp_re_m = np.empty((1, ns2)); wpp_re_r = np.empty((1, ns2))
        wpp_im_m = np.empty((1, ns2)); wpp_im_r = np.empty((1, ns2))
        wpm_m = np.empty((1, ns2)); wpm_r = np.empty((1, ns2))
        Cs_m = np.empty((ns2, n_m)); Cs_r = np.empty((ns2, n_m))
        Ss_m = np.empty((ns2, n_m)); Ss_r = np.empty((ns2, n_m))
        for si in range(ns2):
            k = yv * s2_iv[si]
            ck = mp.iv.cos(k); sk = mp.iv.sin(k)
            dk = c0 - 2 * d * ck
            sk2 = mp.iv.sin(k / 2)
            phi_k = (2 * (1 + bs) / 3) * (sk2 * sk2) / dk
            wt = mp.iv.exp(-u_eff * phi_k) * ds2_iv[si]
            rpr = (ck - bs) / dk; rpi = sk / dk
            w0_m[0, si], w0_r[0, si] = iv_to_f64_mid_rad(wt)
            wp_re_m[0, si], wp_re_r[0, si] = iv_to_f64_mid_rad(wt * rpr)
            wp_im_m[0, si], wp_im_r[0, si] = iv_to_f64_mid_rad(wt * rpi)
            wpp_re_m[0, si], wpp_re_r[0, si] = iv_to_f64_mid_rad(wt * (rpr * rpr - rpi * rpi))
            wpp_im_m[0, si], wpp_im_r[0, si] = iv_to_f64_mid_rad(wt * (2 * rpr * rpi))
            wpm_m[0, si], wpm_r[0, si] = iv_to_f64_mid_rad(wt * (rpr * rpr + rpi * rpi))
            cm_prev = mp.iv.mpf(1); sm_prev = mp.iv.mpf(0)
            c_pos = [cm_prev]; s_pos = [sm_prev]
            for _ in range(M_rng):
                c_nxt = cm_prev * ck - sm_prev * sk
                s_nxt = sm_prev * ck + cm_prev * sk
                c_pos.append(c_nxt); s_pos.append(s_nxt)
                cm_prev, sm_prev = c_nxt, s_nxt
            for mi, m in enumerate(ms):
                am = abs(m)
                cm_v = c_pos[am]
                sm_v = s_pos[am] if m >= 0 else -s_pos[am]
                Cs_m[si, mi], Cs_r[si, mi] = iv_to_f64_mid_rad(cm_v)
                Ss_m[si, mi], Ss_r[si, mi] = iv_to_f64_mid_rad(sm_v)

        m0, r0 = mm_mid_rad(w0_m, w0_r, Cs_m, Cs_r)
        F0_2m[yi] = m0[0]; F0_2r[yi] = r0[0] + err_s_F0

        t1m, t1r = mm_mid_rad(wp_re_m, wp_re_r, Cs_m, Cs_r)
        t2m, t2r = mm_mid_rad(wp_im_m, wp_im_r, Ss_m, Ss_r)
        mm, rr = add_mr(t1m, t1r, t2m, t2r)
        Fp_2m[yi] = mm[0]; Fp_2r[yi] = rr[0] + err_s_Fp

        t1m, t1r = mm_mid_rad(wpp_re_m, wpp_re_r, Cs_m, Cs_r)
        t2m, t2r = mm_mid_rad(wpp_im_m, wpp_im_r, Ss_m, Ss_r)
        mm, rr = add_mr(t1m, t1r, t2m, t2r)
        Fpp_2m[yi] = mm[0]; Fpp_2r[yi] = rr[0] + err_s_Fpp

        mm, rr = mm_mid_rad(wpm_m, wpm_r, Cs_m, Cs_r)
        Fpm_2m[yi] = mm[0]; Fpm_2r[yi] = rr[0] + err_s_Fpp

    dy2_m, dy2_r = vec_iv_to_mr(dy2_iv)
    assert tail_s_Fpp < 1.e-21 and M_r_real.b < 2

    F0_m = np.vstack([F0_1m, F0_2m]); F0_r = np.vstack([F0_1r, F0_2r])
    Fp_m = np.vstack([Fp_1m, Fp_2m]); Fp_r = np.vstack([Fp_1r, Fp_2r])
    Fpp_m = np.vstack([Fpp_1m, Fpp_2m]); Fpp_r = np.vstack([Fpp_1r, Fpp_2r])
    Fpm_m = np.vstack([Fpm_1m, Fpm_2m]); Fpm_r = np.vstack([Fpm_1r, Fpm_2r])
    du_m = np.concatenate([du1_m, dy2_m]); du_r = np.concatenate([du1_r, dy2_r])

    bt_m, bt_r = iv_to_f64_mid_rad(bt)
    # Also bound the integrated three-factor tail separately (see README).
    err_quad_R = 1.e-16 + (bt_m + bt_r) * (err_u_gl6 + err_y_gl6) * (1.0 + 1e-12)
    log(f"[Green] 1D tables certified in {time.time()-t0:.2f}s | "
        f"u_err={err_u_gl6:.2e}, y_err={err_y_gl6:.2e}, s_err={err_s_Fpp:.2e}, max_F_rad={Fpp_r.max():.2e}")

    # -------------------------------------------------------------------------
    # D. Assemble certified R(x) for all O_h-canonical triples 0 <= a <= b <= c <= M_rng,
    # -------------------------------------------------------------------------
    nu_tot = len(du_m)
    gk_u = gamma_f64(nu_tot + 6)

    def dot3_mr(am, ar, bm, br, cm, cr):
        """Outward-rounded bt * sum_u du[u] * a[u] * b[u] * c[u]."""
        ab_m = am * bm
        ab_r = (np.abs(am) * br + ar * np.abs(bm) + ar * br + U_F64 * np.abs(ab_m)) * (1.0 + 64.0 * U_F64)
        abc_m = ab_m * cm
        abc_r = (np.abs(ab_m) * cr + ab_r * np.abs(cm) + ab_r * cr + U_F64 * np.abs(abc_m)) * (1.0 + 64.0 * U_F64)
        t_m = du_m * abc_m
        t_r = (np.abs(du_m) * abc_r + du_r * np.abs(abc_m) + du_r * abc_r + U_F64 * np.abs(t_m)) * (1.0 + 64.0 * U_F64)
        s_m = float(np.sum(t_m))
        s_r = (float(np.sum(t_r)) + gk_u * float(np.sum(np.abs(t_m)))) * (1.0 + 8.0 * gk_u)
        val_m = bt_m * s_m
        val_r = (abs(bt_m) * s_r + bt_r * abs(s_m) + bt_r * s_r + U_F64 * abs(val_m)) * (1.0 + 64.0 * U_F64) + err_quad_R
        return val_m, val_r

    # Under any O_h symmetry g = (perm p, signs s):
    canon_R_m = {}
    canon_R_r = {}
    # For each canonical (a, b, c) with 0 <= a <= b <= c and a+b+c <= M_rng:
    for a in range(M_rng + 1):
        for b in range(a, M_rng + 1 - a):
            for c in range(b, M_rng + 1 - a - b):
                x = (a, b, c)
                ip = (a + M_rng, b + M_rng, c + M_rng)
                im = (-a + M_rng, -b + M_rng, -c + M_rng)
                Mm = np.empty((6, 6), dtype=np.float64)
                Mr = np.empty((6, 6), dtype=np.float64)
                for ax in range(3):
                    ax1, ax2 = (1, 2) if ax == 0 else ((0, 2) if ax == 1 else (0, 1))
                    # ++
                    vm, vr = dot3_mr(Fpp_m[:, ip[ax]], Fpp_r[:, ip[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pp_m[ip[ax]]; vr = (vr + H0_pp_r[ip[ax]] + U_F64 * abs(vm)) * (1.0 + 64.0 * U_F64)
                    Mm[2*ax, 2*ax] = vm; Mr[2*ax, 2*ax] = vr
                    # --
                    vm, vr = dot3_mr(Fpp_m[:, im[ax]], Fpp_r[:, im[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pp_m[im[ax]]; vr = (vr + H0_pp_r[im[ax]] + U_F64 * abs(vm)) * (1.0 + 64.0 * U_F64)
                    Mm[2*ax+1, 2*ax+1] = vm; Mr[2*ax+1, 2*ax+1] = vr
                    # +- and -+
                    vm, vr = dot3_mr(Fpm_m[:, ip[ax]], Fpm_r[:, ip[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pm_m[ip[ax]]; vr = (vr + H0_pm_r[ip[ax]] + U_F64 * abs(vm)) * (1.0 + 64.0 * U_F64)
                    Mm[2*ax, 2*ax+1] = vm; Mr[2*ax, 2*ax+1] = vr
                    Mm[2*ax+1, 2*ax] = vm; Mr[2*ax+1, 2*ax] = vr
                for ax in range(3):
                    for bx in range(ax + 1, 3):
                        cx = 3 - ax - bx
                        for sa, ia in ((0, ip[ax]), (1, im[ax])):
                            for sb, ib in ((0, ip[bx]), (1, im[bx])):
                                vm, vr = dot3_mr(Fp_m[:, ia], Fp_r[:, ia], Fp_m[:, ib], Fp_r[:, ib], F0_m[:, ip[cx]], F0_r[:, ip[cx]])
                                d1 = 2*ax + sa; d2 = 2*bx + sb
                                Mm[d1, d2] = vm; Mr[d1, d2] = vr
                                Mm[d2, d1] = vm; Mr[d2, d1] = vr
                canon_R_m[x] = Mm
                canon_R_r[x] = Mr

    def lookup_R(dx, dy, dz):
        coords = (dx, dy, dz)
        absv = (abs(dx), abs(dy), abs(dz))
        # Sort axes by ascending |coord|
        order = [0, 1, 2]
        if absv[order[0]] > absv[order[1]]: order[0], order[1] = order[1], order[0]
        if absv[order[1]] > absv[order[2]]: order[1], order[2] = order[2], order[1]
        if absv[order[0]] > absv[order[1]]: order[0], order[1] = order[1], order[0]
        key = (absv[order[0]], absv[order[1]], absv[order[2]])
        Cm = canon_R_m[key]
        Cr = canon_R_r[key]
        # Map physical dir d (0..5) -> canonical dir cd (0..5)
        d_map = [0] * 6
        for k in range(3):
            pax = order[k]
            flip = 1 if coords[pax] < 0 else 0
            d_map[2 * pax] = 2 * k + flip
            d_map[2 * pax + 1] = 2 * k + (1 - flip)
        idx = np.array(d_map, dtype=np.int32)
        return Cm[np.ix_(idx, idx)], Cr[np.ix_(idx, idx)]

    S = max_c
    sz = 2 * S + 1
    Y_mid = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    Y_rad = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    X_mid = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    X_rad = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)

    for dx in range(-S, S + 1):
        rem1 = S - abs(dx)
        for dy in range(-rem1, rem1 + 1):
            rem2 = rem1 - abs(dy)
            for dz in range(-rem2, rem2 + 1):
                ix, iy, iz = dx + S, dy + S, dz + S
                # Y(z)[d2, d1] = R(z + D[d1])[d2, d1] - delta_{z==0, d2==d1}
                for d1 in range(6):
                    Rm, Rr = lookup_R(dx + DIRS[d1][0], dy + DIRS[d1][1], dz + DIRS[d1][2])
                    Y_mid[ix, iy, iz, :, d1] = Rm[:, d1]
                    Y_rad[ix, iy, iz, :, d1] = Rr[:, d1]
                if dx == 0 and dy == 0 and dz == 0:
                    for d1 in range(6):
                        Y_mid[ix, iy, iz, d1, d1] -= 1.0
                        Y_rad[ix, iy, iz, d1, d1] += 2.0 * U_F64 * (abs(Y_mid[ix, iy, iz, d1, d1]) + 1.0)
                # X(z)[d2, d1] = R(z + D[d1] + D[d2])[d2, d1] - delta_{d2==d1, z==-D[d2]}
                for d2 in range(6):
                    for d1 in range(6):
                        Rm, Rr = lookup_R(
                            dx + DIRS[d1][0] + DIRS[d2][0],
                            dy + DIRS[d1][1] + DIRS[d2][1],
                            dz + DIRS[d1][2] + DIRS[d2][2],
                        )
                        vm = Rm[d2, d1]; vr = Rr[d2, d1]
                        if d2 == d1 and dx == -DIRS[d2][0] and dy == -DIRS[d2][1] and dz == -DIRS[d2][2]:
                            vm -= 1.0
                            vr += 2.0 * U_F64 * (abs(vm) + 1.0)
                        X_mid[ix, iy, iz, d2, d1] = vm
                        X_rad[ix, iy, iz, d2, d1] = vr

    log(f"[Green] Certified full Y/X tables (L1<={max_c}, {len(canon_R_m)} canon triples) in {time.time()-t0:.2f}s | "
        f"max Y_rad={Y_rad.max():.2e}, max X_rad={X_rad.max():.2e}")
    # Guard the last additions of the analytic errors to the radii.
    assert Y_rad.max() < 1.e-8 and X_rad.max() < 1.e-8
    return Y_mid, Y_rad + 1.e-12, X_mid, X_rad + 1.e-12, S


# =============================================================================

# For x = (x0,x1,x2) store 29^2*x0 + 29*x1 + x2. With |xi| <= 14
# this signed code is also an offset in the flattened Green tables.
# Directions of backward moves, and signed permutations of the old
# directions after insertion at the front (first use normalization).
PRE = np.array([0, 2, 3, 4, 5], dtype=np.int8)
PERM = np.array([[0, 1, 2, 3, 4, 5],
                 [2, 3, 0, 1, 4, 5],
                 [2, 3, 1, 0, 4, 5],
                 [2, 3, 4, 5, 0, 1],
                 [2, 3, 4, 5, 1, 0]], dtype=np.int8)
UNIT = 5 * 10**16
CLAIM_NUM = 464242153
CLAIM_DEN = 10**8


def tables():
    Y, Yr, X, Xr, S = certify_turn_green_arrays(Fraction(79, 400), max_c=14)
    assert S == 14 and max(Yr.max(), Xr.max()) < 1.e-11
    assert max(abs(Y).max(), abs(X).max()) < 0.25
    steps = np.array(DIRS, np.int16) @ np.array([29*29, 29, 1], np.int16)
    return Y.ravel(), X.reshape((-1, 6, 6)), steps


def full_histories(steps):
    """Append at the old end in lexicographic order, avoiding all hits."""
    p = np.array([[steps[0]]], np.int16)
    a = np.array([[0]], np.int8)
    for j in range(1, 12):
        ok = np.empty((len(a), 6), np.bool_)
        last_allowed = 2 * (1 + a.max(axis=1) // 2)
        for lo in range(0, len(a), 50000):
            s = slice(lo, lo+50000)
            last = p[s, -1, None] + steps
            ok[s] = ((np.arange(6) <= last_allowed[s, None]) & (last != 0)
                     & (last[:, :, None] != p[s, None, :]).all(axis=2))
        par, dirs = ok.nonzero()
        b = np.empty((len(dirs), j+1), np.int8)
        b[:, :j] = a[par]
        b[:, j] = dirs
        a = b
        p = np.cumsum(steps[a], axis=1, dtype=np.int16)
    return a, p


def base_graph(a, p, steps):
    """Prepend, then forget the last step. Group equal 11-step prefixes."""
    n, k = a.shape
    scale = 1 << (3*np.arange(k-2, -1, -1, dtype=np.int64))
    key = a[:, 1:] @ scale
    first = np.r_[True, key[1:]//8 != key[:-1]//8]
    pref = np.cumsum(first, dtype=np.int32) - 1
    aa = a[first, :-1]
    assert np.all(key[1:] > key[:-1]) and np.all(a[:, 0] == 0)
    nxt = np.empty((n, 5), np.int32)
    for j, d in enumerate(PRE):
        out = PERM[j, aa] @ scale
        h = np.searchsorted(key, out)
        h[h == n] = 0
        h[key[h] != out] = -1
        nxt[:, j] = h[pref] + 1
        for start in range(0, n, 50000):
            s = slice(start, start+50000)
            hit = (p[s] == -steps[d]).any(axis=1)
            assert np.all(nxt[s, j][~hit] > 0)
            nxt[s, j][hit] = 0
    return nxt


def norm2(z):
    a = (z+14)//29
    x = (a+14)//29
    y = a-29*x
    z = z-29*a
    return x*x + y*y + z*z


def deepen(a, p, steps, lo, nxt, r2):
    """Upgrade eligible transitions in this layer and construct the next."""
    keys = []
    which = []
    for j, d in enumerate(PRE):
        z = p[:, -1] + steps[d]
        rows = np.flatnonzero((nxt[:, j] >= lo) & (norm2(z) <= r2))
        keys.append((nxt[rows, j] - lo)*6 + PERM[j, a[rows, -1]])
        which.append(rows)
    uniq, inv = np.unique(np.concatenate(keys), return_inverse=True)
    del keys
    begin = lo + len(a)
    pos = 0
    for j, rows in enumerate(which):
        nxt[rows, j] = begin + inv[pos:pos+len(rows)]
        pos += len(rows)
    parent = uniq//6
    b = np.empty((len(parent), a.shape[1]+1), np.int8)
    b[:, :-1] = a[parent]
    b[:, -1] = uniq % 6
    nz = np.cumsum(steps[b], axis=1, dtype=np.int16)
    assert np.all(norm2(nz[:, -1]) <= r2)
    nn = nxt[parent]
    for j, d in enumerate(PRE):
        nn[nz[:, -1] == -steps[d], j] = 0
    return b, nz, begin, nn


def entrances(p, steps):
    """One bit for each direction with predecessor inside the taboo set."""
    b = 14*29*29
    lut = np.zeros(2*b+1, np.int8)
    lut[b+steps] = 1 << np.arange(6)
    mask = lut[b + (p[:, :, None] - p[:, None, :])].sum(axis=2, dtype=np.int8)
    bits = 1 << np.arange(6, dtype=np.int8)
    return ((mask[:, :, None] & bits) == 0).reshape(len(p), -1)


def weights(p, tab):
    """Direct one-column residual test. No inverse or condition estimate."""
    t = time.monotonic()
    Y, X, steps = tab
    C = len(X)//2
    n, k = p.shape
    ex = np.empty((n, 5))
    err = 0
    for start in range(0, n, 32768):
        g = p[start:start+32768]
        mask = entrances(g, steps)
        dim = mask.sum(axis=1)
        assert dim.max() <= 62
        for width in np.unique(dim):
            ids = np.flatnonzero(dim == width)
            row, col = np.nonzero(mask[ids])
            dd = (col % 6).reshape(-1, width).astype(np.int32)
            zz = g[ids[row], col//6].reshape(-1, width).astype(np.int32)
            for l0 in range(0, len(ids), 512):
                s = slice(l0, l0+512)
                z, d = zz[s], dd[s]
                i = (C+z)*36 + d*6
                j = -z*36 + d
                M = Y[i[:, :, None] + j[:, None, :]]
                M[:, np.arange(width), np.arange(width)] += 1
                B = Y[i+1]
                f = np.linalg.solve(M, B[:, :, None])[:, :, 0]
                assert np.max(np.sum(abs(f), axis=1)) < 1.01
                res = (M @ f[:, :, None])[:, :, 0] - B
                mx = float(np.max(np.abs(res)))
                assert mx < 1.e-12
                err = max(err, mx)
                ret = X[C-z, :, d]
                W = X[C, :, 1] - (f[:, None, :] @ ret)[:, 0, :]
                ex[start+ids[s]] = W[:, PRE ^ 1] + 2.e-9
    assert ex.max() < .24 and ex.min() > .19
    log(f"length {k}, {n} histories, max residual {err}, {time.monotonic()-t:.2f}s")
    return ex


def integer_weights(nxt, ex):
    """Upper round (ex)^(23/2) in units of 1/UNIT via a checked square."""
    up = np.sqrt(ex)*(1.+1.e-13)
    assert np.all(up > 0) and np.all(up*up > ex*(1.+1.e-14))
    pw = ex.copy()
    for _ in range(10):
        pw *= ex
    pw *= up
    pw *= 1.+1.e-13
    pw *= UNIT
    assert 0 < pw.min() and pw.max() < 2**32-2
    out = np.ceil(pw).astype(np.uint32) + 1
    out[nxt == 0] = 0
    return out


def graph(tab):
    steps = tab[2]
    a, p = full_histories(steps)
    nxt = base_graph(a, p, steps)
    lo = 1
    layers = []
    for r2, size in zip([3, 2, 1, 0], [4162866, 733177, 1055495, 611958]):
        assert len(a) == size
        ex = weights(p, tab)
        if r2:
            b, nz, begin, nn = deepen(a, p, steps, lo, nxt, r2)
        layers.append((nxt, integer_weights(nxt, ex)))
        del ex
        if r2:
            a, p, lo, nxt = b, nz, begin, nn
    return layers


def certify(layers):
    n = sum(len(y) for y, w in layers)
    assert n == 6563496
    for y, w in layers:
        assert y.min() >= 0 and y.max() <= n
    v = np.ones(n+1)
    v[0] = 0
    u = v.copy()
    for _ in range(40):
        pos = 1
        for y, w in layers:
            for start in range(0, len(y), 65536):
                s = slice(start, start+65536)
                nx = y[s]
                u[pos:pos+len(nx)] = np.einsum('ij,ij->i', w[s], v[nx])
                pos += len(nx)
        u /= u.max()
        u[1:] += 1.e-8
        v, u = u, v
    vi = np.maximum(1, np.rint(v*10**8).astype(np.int64))
    vi[0] = 0
    assert vi[1:].min() > 0 and vi.max() <= 110000000
    # All numbers below are integers. The proof checks a fixed bound.
    cap = math.isqrt(UNIT**2 * CLAIM_DEN**21 // CLAIM_NUM**21)
    assert cap**2 * CLAIM_NUM**21 <= UNIT**2 * CLAIM_DEN**21
    assert max(cap, 5*2**32) * int(vi.max()) < (1 << 62)
    pos = 1
    worst = 0.
    for y, w in layers:
        for start in range(0, len(y), 65536):
            s = slice(start, start+65536)
            nx = y[s]
            rr = np.sum(w[s]*vi[nx], axis=1, dtype=np.int64)
            vv = vi[pos:pos+len(nx)]
            worst = max(worst, float(np.max(rr/vv)))  # diagnostic only
            assert np.all(rr <= cap*vv)
            pos += len(nx)
    assert pos == n+1
    log(f"states {n}, max diagnostic ratio {worst}, exact limit {cap}")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("assertions required")
    certify(graph(tables()))
    print(json.dumps({"interval": [str(Fraction(CLAIM_NUM, CLAIM_DEN)), "5"]}))
