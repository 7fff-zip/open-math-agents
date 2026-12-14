# Modified by 7fff-zip from Nyovelt https://github.com/lefttosolve2/open-math-agents/pull/280124 (Apache-2.0). Extend crystal enclosure and sharpen the pair estimate.
# Adapted by 7fff-zip from moussan #272590, Apache-2.0. Refine level losses,
# two independent radial cutoffs, midpoint regions and rational parameters.
"""Two-sided bounds for the 3D Lieb-Oxford constant, in atomic units.

The lower calculation encloses a crystal energy with integer intervals.
The upper calculation checks the constants in the analytic argument in
README.md, which uses Palsson, arXiv:2612.12980v1, as an input.
"""

import json
from fractions import Fraction as Q
from math import isqrt


def lower():
    """Enclose the BCC trial energy on both sides and return its 135-place floor."""
    scale = 1 << 1200
    limit = 480

    def up(n, d):
        return -(-n // d)

    # pi = 6 arcsin(1/2). Successive term ratios are strictly below 1/4.
    term = Q(1, 2)
    partial = Q(0)
    for j in range(300):
        partial += term
        term *= Q((2 * j + 1) ** 2, 8 * (j + 1) * (2 * j + 3))
    p = (6 * scale * partial) // 1
    P = up(6 * scale * (partial + 4 * term / 3), 1)
    assert 3 * scale < p < P < 4 * scale

    # Binomial enclosures (1 - x/n)^n <= exp(-x) <= (1 + x/n)^(-n) with n = 2^500.
    n = 1 << 500
    a = scale - up(P, 4 * n)
    b = up(4 * n * scale ** 2, 4 * n * scale + p)
    for _ in range(500):
        a = a * a // scale
        b = up(b * b, scale)
    assert 0 < a <= b < scale // 2

    direct = [0] * (limit + 1)
    dual = [0] * (limit + 1)
    side = isqrt(limit)
    for i in range(-side, side + 1):
        for j in range(-side, side + 1):
            for k in range(-side, side + 1):
                d = i * i + j * j + k * k
                if 0 < d <= limit and i % 2 == j % 2 == k % 2:
                    direct[d] += 1
                if 0 < 4 * d <= limit and (i + j + k) % 2 == 0:
                    dual[4 * d] += 1
    assert direct[3] == 8 and direct[4] == 6 and dual[8] == 12

    # Enclose direct and dual lattice sums in 2e.
    lo = hi = 0
    e = E = scale
    for q in range(1, limit + 1):
        e, E = e * a // scale, up(E * b, scale)
        if direct[q]:
            # int_0^1 exp(-y s^2) ds = exp(-y) * sum_{j>=0} T_j, y = pi*q/4 < 377.
            # For j >= 1400, 2y/(2j+1) < 754/2801 < 1/3, so remainder < T_1400 / 2.
            t = T = g = G = scale
            for j in range(1, 1401):
                den = 2 * (2 * j + 1) * scale
                t = t * q * p // den
                T = up(T * q * P, den)
                g += t
                G += T
            assert 2 * q * P < (2 * 1401 + 1) * scale * 4 // 3
            G += up(T, 2)
            inv = isqrt(scale ** 2 // q)
            lo += direct[q] * (inv - up(E * G, scale))
            hi += direct[q] * (inv + 1 - e * g // scale)
        if dual[q]:
            d = q // 4
            lo += dual[q] * (e * scale // (d * P))
            hi += dual[q] * up(E * scale, d * p)
    hi += up(54 * (limit ** 2 + 4 * limit + 6) * scale, 1 << limit)
    assert 0 < lo < hi < 2 * scale

    # Certify the 135-place decimal floor of 4^(1/3) * (-e) = 4^(1/3) * (2 - sum)/2.
    digits = 10 ** 135
    left, right = 0, 2 * digits
    while right - left > 1:
        mid = (left + right) // 2
        if (2 * scale * mid) ** 3 <= 4 * (digits * (2 * scale - hi)) ** 3:
            left = mid
        else:
            right = mid
    assert (2 * scale * left) ** 3 <= 4 * (digits * (2 * scale - hi)) ** 3
    assert (2 * scale * right) ** 3 > 4 * (digits * (2 * scale - lo)) ** 3
    return Q(left, digits)


def _lo_pi_upper():
    """Alternating sums in Machin's identity with the indicated parities."""
    def partial(d, n):
        return sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))
    return 16*partial(5, 61) - 4*partial(239, 60)


def root_up(x):
    """Rational upper square root for the oscillation estimate."""
    scale = 10**6
    k = isqrt((x * scale**2) // 1) + 1
    assert Q(k, scale)**2 >= x
    return Q(k, scale)


def loss(t):
    # The good set uses the full oscillation on a ball of radius 2.42 R.
    # The two endpoints may be as far apart as 4.84 R.
    b = Q(292, 100)
    lo, hi = 1-t, 1+t
    # Two radii for the inner part of the ray estimate.
    # Choose the better ratio separately in the two distance regimes.
    long_cost, short_cost = [], []
    for alpha in (Q(1,8),Q(1,7),Q(1,9),Q(1,10),Q(1,6)):
        c = 1/hi - 2*alpha/lo**2
        B = 1/alpha-Q(18,5)*t+8*alpha**2*t**3
        assert 0 < alpha*t < Q(1,2) and c > 0 and B > 0
        long_cost.append((root_up(2*B/3)+root_up(8*Q(484,100)*t))/c)
        short_cost.append((root_up(4*B/3)+root_up(8*t))/c)
    assert c > 0 and 0 < t <= Q(1, 10)
    f = (b*hi/lo)**3 * max(min(long_cost),min(short_cost))**2 / t**3
    return f // 1 + 1


def _lo_gap():
    z = Q(98795,100000)
    u = z**3
    assert Q(39, 40)**3 <= u <= Q(993, 1000)**3
    a, lo = Q(9994, 10000), Q(9, 10)
    D2, D = 2*a*a, Q(1414, 1000)
    k0, k1 = Q(11293, 10000), Q(113, 100)
    assert D2 < D**2 and D2*lo**2 > 1
    assert 1+D < Q(242, 100) and 1 + (2-lo)/lo < Q(242, 100)
    assert k0**2 < Q(4, 25)*D2**3 < k1**2
    flux = Q(1, 5)
    assert (1-k0*lo**3)/3 < flux
    assert (k1-1)/3 + 1/(5*lo**2*D2) < flux
    transport = 4*flux*(1 + D/lo)**3 / (lo*k0)

    # Use both site radii in the pair distance threshold.
    cut1, cut2 = Q(807,1000), Q(912,1000)
    ball1, shift, ball2 = Q(13,100), Q(54,1000), Q(875,10000)
    assert 0 < cut1 < cut2 < a < 1
    assert cut1 + shift + ball1 < 1 and D-shift+ball1 < Q(3, 2)
    assert cut2 + ball2 < 1 and D2-cut1**2 < (Q(3,2)-ball2)**2
    assert D2-cut2**2 < Q(108, 100)**2
    assert 1-cut2**2 < Q(412,1000)**2
    assert Q(108, 100)+Q(412,1000) < Q(3, 2)
    assert max(1/ball1**3, (1-cut1**2/a**2)/ball2**3, 1/(a*(2+a)*(1-a))) < 557
    g = (1-z)**2*(2+z)/2
    overlap = 6*Q(3, 2)**3*557/(lo**10*g*g*k0*u)

    # Charge the loss of packing weight at each oscillation level.
    levels = [Q(j,20000) for j in range(287,2001)]
    assert levels[-1] == 1-lo
    variation = lo**3 * loss(levels[-1])
    for t, v in zip(levels, levels[1:]):
        variation += ((1-t)**3-(1-v)**3)*loss(t)

    # Single-charge comparison from S4--S6 and a second difference of B.
    M = Q(9, 20)*(Q(8, 6)*z**6 - Q(15, 7)*z**7 +
                  Q(10, 9)*z**9 - Q(3, 11)*z**11)
    assert M > 0
    grad = 6*z*z/M
    h = Q(8,1000)
    s = u+h
    assert u > 0 and s+h < 1
    curvature = 1+Q(4, 3)*(1-s)
    penalty = 36/(h*h*(1-s)**2)
    tau = Q(45,100000)
    p = (1-levels[0])**3-1/(k0*u)-tau
    assert p > 0
    j_cost = (variation + transport**2/(4*tau))*grad + p*penalty
    delta = p*curvature / max(200*j_cost, overlap)
    assert Q(63, 10**15) < delta < Q(9, 10)
    return delta


def upper():
    """Return an exact rational upper endpoint in atomic units."""
    value = (Q(9, 10)-_lo_gap())**3 * 4 * _lo_pi_upper()/3
    scale = 10**40
    low, high = 0, 2*scale
    assert 0 < value < 8
    while high-low > 1:
        mid = (low+high)//2
        if Q(mid, scale)**3 >= value:
            high = mid
        else:
            low = mid
    result = Q(high, scale)
    assert result**3 >= value
    assert result < Q('1.4507927586147408363680387457281511568029')
    return result


def decimal(q, places):
    value, remainder = divmod(q * 10**places, 1)
    assert remainder == 0 and value >= 0
    integer, digits = divmod(value, 10**places)
    return f"{integer}.{digits:0{places}d}"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    lo, hi = lower(), upper()
    assert Q("1.444230751526970063601369256780") < lo < hi
    print(json.dumps({"interval": [decimal(lo, 135), decimal(hi, 40)]}))
