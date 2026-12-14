"""Finite-field comparison for the planar XY model. See README.md."""
from fractions import Fraction as Q
import json

UNIT = 10**32
BETA = Q(89108, 100000)
B = Q(17157287, 10**8)
M = Q(1197,1250)


def series(x, bessel):
    """Bounds for I0(2 sqrt(x)) or exp(x)."""
    t = s = Q(1)
    for k in range(1, 41):
        t *= x / (k*k if bessel else k)
        s += t
    ratio = x / (41**2 if bessel else 41)
    assert 0 < ratio < 1 or x == 0
    return s, s+t*ratio/(1-ratio)


def bounds(beta):
    # double angle indices for cosh(2i X) cosh(2j Y)
    return [[series(beta**2 * (i*i+j*j)/2, True)
             for j in range(3)] for i in range(3)]


def dot(coefs, intervals):
    lo = hi = 0
    for v,(l,h) in zip(coefs,intervals):
        lo += v*(l if v>=0 else h)
        hi += v*(h if v>=0 else l)
    return lo,hi


def patch_weights(table):
    t = M*M
    a = [3*(1-t)**2, 4*(1-t*t), 1+6*t+t*t]
    return [dot(a, col) for col in zip(*table)]


def patch(table, width=5, r=4):
    # Scan columns from the left, retaining one previous spin until
    # a plaquette closes. Keep the NW sign fixed + by spin inversion.
    q = patch_weights(table)
    w = [(int(l*UNIT), -int((-h*UNIT)//1)) for l,h in q]
    n = 2*r+2
    mask = (1<<n)-1
    v = [(UNIT, UNIT) if k & (1<<(r+1)) else (0,0) for k in range(mask+1)]
    # At column 1 measure the joint law of SE and NE, then propagate
    # both the numerator's positive and negative masks.
    def column(v, first):
        a = v+v
        for y in range(n-1):
            b = []
            for j in range(2<<n):
                h = (j<<1) & ((2<<n)-1)
                u,z = a[h],a[h+1]
                if first and y <= r:
                    b.append((u[0]+z[0],u[1]+z[1]))
                else:
                    # j holds old y+1, new y and new y+1 in bits 0,n-1,n.
                    s = (j&1) + ((j>>(n-1))&1) + (j>>n)
                    l,h = w[abs(s-2)]
                    L,H = w[abs(s-1)]
                    b.append(((u[0]*l+z[0]*L)//UNIT,
                              (u[1]*h+z[1]*H+UNIT-1)//UNIT))
            a=b
        return [(a[2*i][0]+a[2*i+1][0],a[2*i][1]+a[2*i+1][1]) for i in range(mask+1)]

    v=column(v, True)
    u=[p if (k>>r)&3==3 else (0,0) for k,p in enumerate(v)]
    for _ in range(width):
        v=column(v,False)
        u=column(u,False)
    # The sum of three pair products is 4 times the all-equal
    # indicator minus 1. NW has already been fixed to +.
    return 4*Q(sum(p[0] for p in u),sum(p[1] for p in v))-1


def test(beta, width=5, r=4):
    assert (3-B)**2 > 8 and 0 < B < 1
    assert (6*beta)**2 < 2*Q(379,100)**2
    assert series(Q(379,100),False)[1] < (1+M)/(1-M)
    tab = bounds(beta)
    D = patch(tab,width,r)
    assert 0 < D < 3
    mu = [dot([3-D,4,1+D],row) for row in tab]
    zl,zh = dot([3,4,1],mu)
    al,ah = dot([-1,0,1],mu)
    cl,ch = dot([3,-4,1],mu)
    assert min(zl,al,cl)>0
    a,c = ah/zl,ch/zl
    return D,cl/zh-B*B,B-a*(1-B)-c,B-a+B*cl/zh-B*B*a


if __name__ == '__main__':
    assert __debug__ and min(test(BETA))>0
    print(json.dumps({'interval':['0',str(1/BETA)]}))
