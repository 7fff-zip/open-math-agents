"""All two-setting facets with four Bob outcomes, via assignment comparisons.
The two-setting four-outcome count includes exchange of the two parties.
For context and the proof see README.md. No stored facet data are used.
"""
import argparse
import json
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd, prod
from operator import or_

N = range(4)
P = tuple(permutations(N))
I = tuple(product(range(1, 4), repeat=2))


def value(v, i, j):
    return v[(i - 1) * 3 + j - 1] if i and j else 0


def rebase(v, p, q, swap=False):
    if swap:
        return tuple(
            value(v, p[j], q[i])
            - value(v, p[0], q[i])
            - value(v, p[j], q[0])
            + value(v, p[0], q[0])
            for i, j in I
        )
    return tuple(
        value(v, p[i], q[j]) - value(v, p[0], q[j]) - value(v, p[i], q[0]) + value(v, p[0], q[0])
        for i, j in I
    )


def initial(orders):
    rays = []
    for i, order in enumerate(orders, 1):
        for k in range(1, 4):
            cut = set(order[k:])
            rays.append(tuple(int(a == i) * ((b in cut) - (0 in cut)) for a, b in I))
    return [(v, 511 ^ (1 << k)) for k, v in enumerate(rays)]


def representatives():
    # Permute the last three rows freely, permute columns and reverse
    # every order simultaneously (global reversal of the heights).
    done = set()
    for orders in combinations_with_replacement(P, 3):
        if orders in done:
            continue
        for p in P:
            T = [tuple(p[i] for i in t) for t in orders]
            done.add(tuple(sorted(T)))
            done.add(tuple(sorted(t[::-1] for t in T)))
        yield orders
    assert len(done) == 2600


def split(C, vals, flag):
    pos = []
    neg = []
    zero = []
    for (v, m), a in zip(C, vals):
        if a > 0:
            pos.append((v, m, a))
        elif a < 0:
            neg.append((v, m, a))
        else:
            zero.append((v, m | flag))
    if not pos or not neg:
        return (C,)
    crossing = []
    for u, m, a in pos:
        for v, n, b in neg:
            mask = m & n
            if sum((r & mask) == mask for _, r in C) != 2:
                continue
            w = tuple(a * y - b * x for x, y in zip(u, v))
            d = gcd(*w)
            crossing.append((tuple(t // d for t in w), mask | flag))
    common = zero + crossing
    assert common
    return (common + [(u, m) for u, m, a in pos], common + [(u, m) for u, m, a in neg])


def cell2(C):
    cuts = [(i, j, a, b) for i, j in combinations(range(1, 4), 2) for a, b in combinations(N, 2)]

    def rec(C, k):
        while k < len(cuts):
            i, j, a, b = cuts[k]
            vals = [value(v, i, a) + value(v, j, b) - value(v, i, b) - value(v, j, a) for v, _ in C]
            k += 1
            if min(vals) < 0 < max(vals):
                for D in split(C, vals, 1 << (k + 8)):
                    yield from rec(D, k)
                return
        yield C

    yield from rec(C, 0)


def first():
    for orders in representatives():
        yield from cell2(initial(orders))


@cache
def allcost(v, forms):
    return tuple(sum(v[i] for i in cols) for cols in forms)


def matrices(k):
    for R in combinations(N, k):
        for S in combinations(N, k):
            yield tuple(
                tuple((i - 1) * 3 + j - 1 for i, j in zip(R, p) if i and j) for p in permutations(S)
            )


matrixlist = list(matrices(3)) + list(matrices(4))
tasks = [(forms, s) for forms in matrixlist for s in (1, -1)]


def chambers(C, k=0, nextbit=27):
    # Choose the winner at a strict interior sample. If it loses on any
    # extreme ray, cut by that comparison and retry on both subcones.
    while k < len(tasks):
        forms, s = tasks[k]
        totals = [allcost(v, forms) for v, m in C]
        combined = [sum(r) * s for r in zip(*totals)]
        j = max(range(len(forms)), key=combined.__getitem__)
        violation = None
        for cost in totals:
            if s == 1:
                if cost[j] == max(cost):
                    continue
                l = cost.index(max(cost))
            else:
                if cost[j] == min(cost):
                    continue
                l = cost.index(min(cost))
            violation = [c[j] - c[l] for c in totals]
            break
        if violation is None:
            k += 1
            continue
        assert min(violation) < 0 < max(violation)
        for D in split(C, violation, 1 << nextbit):
            yield from chambers(D, k, nextbit + 1)
        return
    yield C


def compute():
    start = time.monotonic()
    V = set()
    n = 0
    t = time.monotonic()
    for i, C in enumerate(first(), 1):
        for D in chambers(C):
            V.update(v for v, m in D)
            n += 1
        if time.monotonic() - t > 6:
            t = time.monotonic()
            print(
                "sector",
                i,
                "cones",
                n,
                "raw rays",
                len(V),
                "elapsed",
                round(t - start, 2),
                file=sys.stderr,
                flush=True,
            )
    print("total", i, n, len(V), "time", time.monotonic() - start, file=sys.stderr, flush=True)
    seen = set()
    reps = []
    for v in sorted(V):
        if v in seen:
            continue
        orbit = {rebase(v, p, q, t) for p in P for q in P for t in (0, 1)}
        orbit.update([tuple(-x for x in a) for a in orbit])
        seen.update(orbit)
        reps.append(min(orbit))
    print(
        "ray orbits",
        len(reps),
        "labelled",
        len(seen),
        "elapsed",
        time.monotonic() - start,
        file=sys.stderr,
    )
    return sorted(reps)


F = 65535


def spanning_trees():
    for parents in product(N, repeat=3):
        q = (0,) + parents
        if not all(q[q[q[i]]] == 0 for i in N):
            continue
        done = {0}
        edges = []
        while len(done) < 4:
            for i in N:
                if i not in done and q[i] in done:
                    done.add(i)
                    edges.append((i, q[i]))
        yield edges


TREES = list(spanning_trees())
assert len(TREES) == 16


def upper(v):
    H = [[value(v, i, j) for j in N] for i in N]
    diff = [[sorted({H[i][j] - H[k][j] for j in N}) for k in N] for i in N]
    planes = set()
    for edges in TREES:
        for delta in product(*(diff[i][k] for i, k in edges)):
            p = [0] * 4
            for (i, k), t in zip(edges, delta):
                p[i] = p[k] + t
            planes.add(tuple(p))
    cells = set()
    for p in planes:
        q = [max(H[i][j] - p[i] for i in N) for j in N]
        m = sum(1 << (4 * i + j) for i in N for j in N if p[i] + q[j] == H[i][j])
        if connected(m):
            cells.add(m)
    return tuple(sorted(cells))


@cache
def connected(m):
    if m.bit_count() < 7:
        return False
    r = [m >> (4 * i) & 15 for i in N]
    if min(r) == 0:
        return False
    u = r[0]
    for _ in range(3):
        for s in r:
            if u & s:
                u |= s
    return u == 15


@cache
def relations(m):
    # For each edge not in a spanning tree, the alternating sum on its
    # fundamental cycle is zero. Keep entries off row and column zero.
    assert connected(m)
    potential = {0: (0,) * 9}
    remaining = {(i, j + 4) for i in N for j in N if m >> (4 * i + j) & 1}

    def edge(i, j):
        return tuple(int((i, j - 4) == c) for c in I)

    while len(potential) < 8:
        i, j = next((i, j) for i, j in remaining if (i in potential) != (j in potential))
        remaining.remove((i, j))
        a, b = (i, j) if i in potential else (j, i)
        potential[b] = tuple(x - y for x, y in zip(edge(i, j), potential[a]))
    return tuple(
        tuple(x - y - z for x, y, z in zip(edge(i, j), potential[i], potential[j]))
        for i, j in sorted(remaining)
    )


def rank(rows):
    P = {}
    for v in rows:
        for i in range(9):
            if not v[i]:
                continue
            if i not in P:
                P[i] = v
                break
            u = P[i]
            v = tuple(u[i] * a - v[i] * b for a, b in zip(v, u))
    return len(P)


def covers(cells, limit, full):
    out = defaultdict(list)
    for k in range(2, min(len(cells), limit) + 1):
        for row in combinations(cells, k):
            m = reduce(or_, row)
            if not full or m == F:
                out[m].append(row)
    return out


@cache
def enough(L, R, k):
    if len(L) + len(R) < k:
        return False
    return rank(L + R) == k


def group(rows, S):
    groups = defaultdict(list)
    for row in rows:
        Z = tuple(sorted(q for m in row for q in relations(m & S)))
        groups[Z].append(tuple(sorted(m & S for m in row)))
    return groups


def oriented(h, limit):
    A = upper(h)
    B = upper(tuple(-x for x in h))
    assert max(len(A), len(B)) <= 12
    assert rank(q for m in A + B for q in relations(m)) == 8
    U = covers(A, limit, True)[F]
    L = covers(B, limit, False)
    cache = {}
    for S, lower in L.items():
        required = S.bit_count() - 8
        if required < 1:
            continue
        let = tuple(m for m in A if connected(m & S))
        if not let or reduce(or_, let) != F:
            continue
        if let not in cache:
            cache[let] = [u for u in U if all(m in let for m in u)]
        T = cache[let]
        if not T:
            continue
        low = group(lower, S)
        for X, up in group(T, S).items():
            for Y, lo in low.items():
                if enough(X, Y, required):
                    yield from product(up, lo)


def matrices_oriented(fan):
    used = set()
    for v in fan:
        for h in (v, tuple(-x for x in v)):
            if h in used:
                continue
            orbit = {rebase(h, p, q, t) for p in P for q in P for t in (0, 1)}
            used.update(orbit)
            yield min(orbit), len(orbit)


def sites(p, q, t):
    return tuple((4 * p[j] + q[i]) if t else (4 * p[i] + q[j]) for i, j in product(N, repeat=2))


GROUP = [(p, q, t, sites(p, q, t)) for p in P for q in P for t in (0, 1)]
assert len({x[-1] for x in GROUP}) == 1152


@cache
def bits(m):
    return tuple(i for i in range(16) if m >> i & 1)


def transport(m, g):
    return sum(1 << g[i] for i in bits(m))


@cache
def images(m):
    return tuple(transport(m, g) for p, q, t, g in GROUP)


def standard(A, B):
    # All Bob transformations, plus sorting outcomes and Alice settings.
    n = len(A)
    return min(
        tuple(sorted((tuple(sorted(x[:n])), tuple(sorted(x[n:])))))
        for x in zip(*(images(m) for m in A + B))
    )


def transpose(A, B):
    # Tight sets for each Bob site, indexed by Alice's two answers.
    assert len(A) == len(B) == 4
    first = [0] * 4
    second = [0] * 4
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            key = 1 << (4 * i + j)
            for x in bits(a & b):
                first[x // 4] |= key
                second[x % 4] |= key
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            assert (a & b) == sum(
                1 << k for k in range(16) if first[k // 4] & second[k % 4] & (1 << (4 * i + j))
            )
    return tuple(first), tuple(second)


def canon(A, B):
    return min(standard(A, B), standard(*transpose(A, B)))


def expanded4(fan):
    p = standard((F ^ 15, F, F, F), (F,) * 4)
    seen = {p}
    labels = 64
    for h, size in matrices_oriented(fan):
        for A, B in oriented(h, 4):
            assert reduce(or_, A) == reduce(or_, B) == F

            def opts(R):
                return [t for t in combinations_with_replacement(R, 4) if set(t) == set(R)]

            for a, b in product(opts(A), opts(B)):
                seen.add(standard(a, b))
                labels += size * len(set(permutations(a))) * len(set(permutations(b)))
    print("before party exchange", len(seen), "labelled", labels, file=sys.stderr)
    assert all(standard(*transpose(*R)) in seen for R in seen)
    return sorted({canon(*R) for R in seen}), labels


def lengths(D):
    out = []
    while D:
        i = next(iter(D))
        q = i
        n = 0
        while q in D:
            q = D.pop(q)
            n += 1
        assert q == i
        out.append(n)
    return tuple(sorted(out))


def patterns(fan, requested=None):
    # Aggregate the cycle index of the little groups of the 30 ray orbits.
    labelled = Counter()
    counts = Counter()
    total = 0
    hist = Counter()
    for k, h in enumerate(fan):
        sym = []
        for p, q, t, g in GROUP:
            v = rebase(h, p, q, t)
            if v == h or all(x == -y for x, y in zip(v, h)):
                sym.append((g, v != h))
        # Rule out an incomplete site set on the negative orientation too.
        for A, B in oriented(tuple(-x for x in h), 12):
            assert reduce(or_, A) == reduce(or_, B) == F
        assert 2304 % len(sym) == 0
        local = Counter()
        seen = set()

        @cache
        def act(m, sym=sym):
            return tuple(transport(m, g) for g, neg in sym)

        @cache
        def move(R):
            return tuple(tuple(sorted(mm)) for mm in zip(*(act(m) for m in R)))

        @cache
        def signature(R, i, swap):
            if swap:
                return lengths({m: act(act(m)[i])[i] for m in R})
            return lengths({m: act(m)[i] for m in R})

        raw = 0
        for A, B in oriented(h, 12):
            raw += 1
            assert reduce(or_, A) == reduce(or_, B) == F
            if (A, B) in seen:
                continue
            orbit = set()
            for i, ((g, swap), a, b) in enumerate(zip(sym, move(A), move(B))):
                orbit.add((b, a) if swap else (a, b))
            seen.update(orbit)
            total += len(orbit)
            hist[tuple(sorted((len(A), len(B))))] += 1
            if requested and sorted(requested) == sorted((len(A), len(B))):
                print(json.dumps({"height": h, "masks": [A, B]}))
            labelled[(len(A), len(B))] += len(orbit) * 2304 // len(sym)
            for i, ((g, swap), a, b) in enumerate(zip(sym, move(A), move(B))):
                if (a, b) != ((B, A) if swap else (A, B)):
                    continue
                sig = (
                    (signature(A, i, swap),)
                    if swap
                    else tuple(sorted((signature(A, i, swap), signature(B, i, swap))))
                )
                local[sig] += len(orbit)
        assert len(seen) == raw
        for key, n in local.items():
            counts[key] += Fraction(n, len(sym))
        print("height", k, "order", len(sym), "patterns so far", total, file=sys.stderr, flush=True)
        enough.cache_clear()
    assert sum(hist.values()) == sum(counts.values())
    print("core counts by distinct outcomes", sorted(hist.items()), file=sys.stderr)
    return counts, labelled


@cache
def ways(lengths, n):
    if n < sum(lengths):
        return 0
    v = [1] + [0] * n
    for k in lengths:
        v = [0] * k + v[:-k]
        for j in range(k, n + 1):
            v[j] += v[j - k]
    return v[n]


def onto(n, k):
    return sum((-1) ** (k - j) * comb(k, j) * j**n for j in range(k + 1))


def evaluate(counts, labelled, n):
    t = 1 + sum(w * prod(ways(a, n) for a in key) for key, w in counts.items())
    assert t.denominator == 1
    return int(t), 16 * n + sum(m * onto(n, a) * onto(n, b) for (a, b), m in labelled.items())


def geometry(m):
    # The rank of the rows of a bipartite graph is eight minus its
    # number of components, counting isolated vertices.
    labels = list(range(8))
    forest = []
    extra = []
    for k in bits(m):
        i, j = k // 4, k % 4 + 4
        a, b = labels[i], labels[j]
        if a == b:
            extra.append((i, j))
        else:
            labels = [a if t == b else t for t in labels]
            forest.append((i, j))
    return forest, extra


def deficit_table():
    return [7 - len(geometry(m)[0]) for m in range(65536)]


DEF = None


@cache
def constraints(m):
    tree, other = geometry(m)
    if not other:
        return ()

    def unit(i, j):
        return tuple(int((i, j - 4) == c) for c in I)

    potentials = {}
    while tree:
        if not any((a in potentials) ^ (b in potentials) for a, b in tree):
            potentials[tree[0][0]] = (0,) * 9
        for i, j in tree[:]:
            if (i in potentials) ^ (j in potentials):
                s, t = (i, j) if i in potentials else (j, i)
                potentials[t] = tuple(a - b for a, b in zip(unit(i, j), potentials[s]))
                tree.remove((i, j))
    return tuple(
        tuple(x - y - z for x, y, z in zip(unit(i, j), potentials[i], potentials[j]))
        for i, j in other
    )


def rank_and_normal(A, B):
    # Basis of 49 coordinates, in order (1, A0, A1) times (1, B0, B1),
    # omitting the fourth outcome from each block.
    def side(x, y):
        return (1,) + tuple(int(a == z) for a in (x, y) for z in range(3))

    tight = []
    other = []
    indices = []
    for i, j, k, l in product(N, repeat=4):
        t = tuple(a * b for a in side(i, j) for b in side(k, l))
        if (A[i] & B[j]) >> (4 * k + l) & 1:
            tight.append(t)
            indices.append(64 * i + 16 * j + 4 * k + l)
        else:
            other.append(t)
    M = {}
    for v in tight:
        for i in range(49):
            if not v[i]:
                continue
            if i not in M:
                M[i] = tuple(t // gcd(*v) for t in v)
                break
            u = M[i]
            v = tuple(u[i] * a - v[i] * b for a, b in zip(v, u))
    assert len(M) == 48 and other
    c = [int(i not in M) for i in range(49)]
    for i in sorted(M, reverse=True):
        u = M[i]
        a = -sum(x * y for x, y in zip(c, u))
        c = [x * u[i] for x in c]
        c[i] = a

    def slack(v):
        return sum(x * y for x, y in zip(c, v))

    d = gcd(*c) * (1 if slack(other[0]) > 0 else -1)
    c = [x // d for x in c]
    assert all(not slack(v) for v in tight) and all(slack(v) > 0 for v in other)
    return c, indices


@cache
def orders(row):
    return tuple(sorted(set(permutations(row))))


def oriented_index(E):
    labels = {}
    total = Counter()
    for i, (A, B) in enumerate(E):
        for X, Y in [(A, B), transpose(A, B)]:
            for t in zip(*(images(m) for m in X + Y)):
                r, s = tuple(sorted(t[:4])), tuple(sorted(t[4:]))
                assert labels.setdefault((r, s), i) == labels.setdefault((s, r), i) == i
    for (r, s), i in labels.items():
        total[i] += len(orders(r)) * len(orders(s))
    return labels, total


def matching(f):
    a, b, c, d = f

    @cache
    def match(row):
        groups = {}
        for p, q, r, s in orders(row):
            u, v, w, t = a & p, b & q, c & r, d & s
            score = DEF[u] + DEF[v] + DEF[w] + DEF[t]
            if score <= 2:
                groups.setdefault((score, tuple(sorted((u, v, w, t)))), []).append((p, q, r, s))
        return [(score, U, reduce(or_, U), L) for (score, U), L in groups.items()]

    return match


@cache
def partial(R, S):
    masks = [m & S for m in R]
    loss = sum(DEF[m] for m in masks)
    if loss > 2:
        return loss, ()
    return loss, tuple(q for m in masks for q in constraints(m))


@cache
def relations_rank(X, Y):
    return rank(X + Y)


def is_ridge(U, V, S):
    if DEF[S]:
        return False
    d, X = partial(U, S)
    if d > 2:
        return False
    e, Y = partial(V, S)
    target = S.bit_count() - 7 + d + e - 2
    if d + e > 2 or len(X) + len(Y) < target:
        return False
    return relations_rank(X, Y) == target


def graph(E, listing=-1):
    global DEF
    DEF = deficit_table()
    index, weights = oriented_index(E)
    counts = []
    for i, (A, B) in enumerate(E):
        start = time.monotonic()
        left, right = matching(A), matching(B)
        tally = Counter()
        tested = 0
        for (r, s), j in index.items():
            first = left(r)
            if not first:
                continue
            second = right(s)
            for d, U, H, P0 in first:
                for e, V, K, P1 in second:
                    if d + e > 2:
                        continue
                    tested += 1
                    if is_ridge(U, V, H & K):
                        tally[j] += len(P0) * len(P1)
                        if i == listing:
                            print(json.dumps({"target": j, "settings": [P0, P1]}))
        assert tally
        counts.append(tally)
        print(
            "representative",
            i,
            "tested",
            tested,
            "degree",
            sum(tally.values()),
            "seconds",
            round(time.monotonic() - start, 3),
            file=sys.stderr,
            flush=True,
        )
        left.cache_clear()
        right.cache_clear()
        partial.cache_clear()
        relations_rank.cache_clear()
    for i, row in enumerate(counts):
        for j, n in row.items():
            assert weights[i] * n == weights[j] * counts[j][i]
    total = sum(weights[i] * sum(row.values()) for i, row in enumerate(counts))
    assert total % 2 == 0
    return sum(weights.values()), total // 2


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    opt = argparse.ArgumentParser()
    opt.add_argument("--facets", action="store_true")
    opt.add_argument("--neighbors", type=int, default=-1, metavar="INDEX")
    opt.add_argument("--count", type=int, default=5, metavar="A")
    opt.add_argument("--cores", nargs=2, type=int, metavar=("U", "V"))
    args = opt.parse_args()
    assert args.count >= 2
    fan = compute()
    assert len(fan) == 30
    counts, labelled = patterns(fan, args.cores)
    print("nonpositivity cores", sum(counts.values()), file=sys.stderr)
    print(
        "distinguished parties at",
        args.count,
        "Alice outcomes",
        evaluate(counts, labelled, args.count),
        file=sys.stderr,
    )
    E, n = expanded4(fan)
    assert -1 <= args.neighbors < len(E)
    for k, (A, B) in enumerate(E):
        c, sites = rank_and_normal(A, B)
        if args.facets:
            print(json.dumps({"class": k, "masks": [A, B], "coeff": c, "tight": sites}))
    size, ridges = graph(E, args.neighbors)
    print("labelled", size, "ridges", ridges, file=sys.stderr)
    assert evaluate(counts, labelled, 4) == (46, n)
    assert size == n
    print(json.dumps({"interval": [str(len(E))] * 2}))


if __name__ == "__main__":
    main()
