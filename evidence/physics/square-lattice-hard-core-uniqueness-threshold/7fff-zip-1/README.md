# Uniqueness for the hard-core model on the square lattice through 2.8595

**Claim.** `["5719/2000", "5.3506"]`, that is 2.8595 ≤ λ_u ≤ 5.3506.

The new result is uniqueness of the hard-core Gibbs measure on ℤ² for **every** activity in (0, 2.8595]. The upper end is the permitted value of [Blanca, Chen, Galvin, Randall and Tetali](https://arxiv.org/abs/1611.01115). The precise threshold remains open.

Adapted under Apache-2.0 from TataSatyaPratheek [#292843](https://github.com/lefttosolve2/open-math-agents/pull/292843). The program and proof below build on that contribution. Its run.py has SHA-256 `8c49356a043b6c6ac7fd06f3a3cb805a8cd4095e19e4e2c297aa1dfff79a465f`.

The change is to extend the last band from 2.859 to 5719/2000. All three bands are recomputed. The overlap test $(1+14/5)^{64}\ge(1+5719/2000)^{63}$ is checked exactly, along with contraction over the entire last band. Run `python -I run.py` with the project requirements.

**Builds-on: #284547** (commit `517d8391494b532385d14f296c5d57185fda5eb4`, Apache-2.0). That PR in turn builds on mrcoven94 (#283247), and earlier on nikcron (#261465), MoistGavin (#267469) and NotoriousPyro (#270994).

## 1. Finite regions and geometry

Use a finite box and condition on an admissible exterior. Remove the sites
forbidden by occupied exterior neighbors. In a remaining graph let $R$ be
the occupied to vacant probability ratio at a vertex, and put
$h=\log(1+R)$. Delete that vertex, visit its remaining neighbors in order,
and delete each after querying it. If $h_j$ are their messages at the times
of their queries, then
$$
 R=\lambda\exp(-\sum_j h_j).
$$
Indeed $R/\lambda$ is the probability after removing the vertex that all
its neighbors are vacant. Condition successively on their vacancies.
Unrolling this relation gives a tree of queries. We only need the initial
part of this tree well inside the box, with at least three extra lattice
layers free from boundary effects. There the only holes are due to previous
deletions.

In each nonroot call put the queried vertex at the origin and its parent
at $(-1,0)$. A wall records sites certainly deleted. Within graph distance
one in the original lattice and on $(-1,\pm1)$ the wall is exact, so that
unmarked sites there are available. Farther away it can omit deletions.
The root can use cyclic order. Its children have the parent and some
subset of the two rear diagonals deleted, with the opposite root neighbor
possibly omitted. The four initial states cover these cases.

Complete the second Manhattan shell by trying all additional deletions at
$(2,0),(1,\pm1),(0,\pm2)$. The remaining site $(-2,0)$ cannot be reached
in two steps through a live first neighbor. For the extra test in
`automaton`, each missing first neighbor other than the parent must have
at least one deleted neighbor on the second shell. In fact the previous
queries on the path are connected, and all earlier siblings removed along
it are adjacent to this path. Thus any such missing neighbor lies in a
connected set of deleted sites containing the distinct parent. The origin
is available and all the other neighbors of the missing site are on the
resolved shell. In particular an actual completion always passes.

The crop starts at the origin. At each round it adds all neighbors to the
reached set, notes the wall sites hit and removes them from the reached
set. It stops after the stated radius or the round hitting the wall budget.
It keeps the sites hit and both deleted rear diagonals, and chooses a
canonical reflection about the incoming axis. The budget always exceeds
three. All marked first neighbors and all marks reachable in two steps
via an available first neighbor therefore survive. The bit layout has an
extra layer of padding, including for the last neighbor expansion.

After resolving and cropping, query forward, up, down in the resulting
frame, skipping deleted neighbors. For each child, add the current site
and earlier neighbors to the deletions, translate and rotate into its
frame, and crop again. Every first neighbor of that child is the parent
or was reachable in two steps through it. Its rear diagonals were first
neighbors of the parent. Their new status, including earlier siblings,
is known exactly. Thus the invariant holds inductively. A discarded
faraway mark is only forgotten. It never asserts availability.
Permuting the terms of an already constructed sum does not alter it.
The loop over the growing list of states exhausts these transitions.
The code also checks that all scenarios at any state have the same
number $d$ of children.

## 2. One inequality for a band

Take a band $L\le\lambda\le A$ with $\lambda>0$. Write
$t=\log(1+\lambda)$, $T=\log(1+A)$, and use the coordinate $x=Th/t$.
Then $0<x\le T$. Define
$$
 p_t(x)=1-e^{-tx/T},\qquad
 S_t(x)=\frac{T}{t}\log\frac{e^t-1}{e^{tx/T}-1}
       =\int_x^T\frac{dz}{p_t(z)}.
$$
The sum of child coordinates is $S_t(x)$ and the absolute derivative
with respect to **each** child coordinate is $p_t(x)$. At fixed $x$,
$S_t$ decreases with $t$ while $p_t S_t$ increases. The latter is the
integral of $p_t(x)/p_t(z)$, whose logarithmic derivative has the sign of
$f(tx/T)-f(tz/T)$ for the decreasing function $f(y)=y/(e^y-1)$.
Consequently $S_T(x)\le S_t(x)\le dT$, so the closed domain used for
degree $d$ can be taken to be
$$
 I_d=[\log(1+A/(1+A)^d),\,T].
$$
This includes the singleton $I_0$. A leaf's derivative vanishes but its
message still matters in sums.

The program chooses $\rho=1-2^{-q}$ and checks
$(1+L)^{2^q}\ge(1+A)^{2^q-1}$ by rational powers with integer exponents.
Thus $t/T\ge\rho$ and concavity in $t$ gives $p_t\ge\rho p_T$.
The successive band ends are $2.6, 2.8,\mathrm{2.8595}$ with
$q=0,4,6$, starting at zero.

For each state $i$ let
$$
 g_i(x)=\min_u\{F_{iu}+u x\},\qquad
 B_{iv}=\max_{\text{scenarios of }i}\sum_{j\text{ child}} F_{jv}.
$$
Here $u,v$ are slopes on the same finite grid.
For every common slope $v$, the sum of child potentials is bounded by
$B_{iv}+v S_t(x)$. Set $P=p_T$ and $S=S_T$. For $B=B_{iv}$ put
$\bar B=\max(B,\rho B)$. We have
$$
 p_t(x)\sum_j g_j(x_j)
 \le \max\bigl(0,P(x)(\bar B+v S(x))\bigr).
$$
For $v\ge0$ use $p_t B\le P\bar B$ and $p_t S_t\le PS$.
For $v<0$, first use $B+v S_t\le \bar B+v S$, then use $p_t\le P$
when the upper bracket is positive. Rounding $\bar B$ upward is safe.

For each cell of $I_d$, the verifier picks a single $v$. It proves that
the right side is at least $\eta=12/(mZ)$ below **every** affine
function $F_{iu}+u x$, where $Z=10^6$ and $m$ is the accepted slope
denominator for this band. For degree zero it also checks the endpoint
$T$. Hence $g_i\ge\eta$ everywhere on its domain, and
$$
 p_t(x)\sum_j g_j(x_j)\le g_i(x)-\eta.
$$

## 3. Why this implies uniqueness

There are finitely many continuous potentials on compact domains with a
common finite maximum $M$. Interpolate the normalized messages linearly
at depth $k$ in the common initial query tree of two boundary conditions.
Recompute all earlier levels. All coordinates stay in their stated
domains by the sum identity and $0\le x_j\le T$. Measure the speed at a
site by $|\dot x|/g_i(x)$. It is at most $T/\eta$ at the frontier, and
at any nonroot site with children it is at most $1-\eta/M$ times the
largest child speed. Leaves have zero speed below the frontier.
The root costs at most a fixed factor $4M$ in ordinary coordinates.
Integration shows that boundary variation in the single-site marginal
tends to zero as $k$ grows.

For joint laws, order occupations upward on even sites and downward
on odd sites. Couple the finite-box heat baths using the same random
site and uniform random number to update them. A site is occupied with
probability $\lambda/(1+\lambda)$ if all neighbors are vacant, and zero
otherwise. This update preserves the order, so all exterior choices are
bracketed by the two checkerboard exteriors. The common empty start is
admissible. The finite chains converge by detailed balance, irreducibility
through the empty state and a self-loop. In an ordered coupling of the
limiting laws, disagreement on any fixed set is bounded by the sum of
the extreme single-site differences there. This goes to zero. Conditioning
infinite Gibbs measures on the exterior now gives equality on every
cylinder. Existence follows by a diagonal limit of finite-volume measures,
since each finite conditional Gibbs identity is local.

## 4. Exact replay

The search can suggest arbitrary integers. Only `T <= F` entrywise
in `certify` accepts. Here the code variable `T` is the required intercept
table. In each grid the slopes are $u=a/m$ for integers $-2m\le a\le4m$.
Intercepts and the child sums are in units $1/(mZ)$. A missing slot uses
a zero row. The maximum over scenarios is exact and the signed correction
adds $\lceil\max(0,-B_{\rm int})/2^q\rceil$ to the integer sum.
Consecutive differences suggest slopes in `choose`. No convexity or
optimality of that choice is assumed.

Use rational odds $r$ including every domain cutoff. At a knot,
$x=\log(1+r)$, $P=r/(1+r)$ and $S=\log(A/r)$.
The arrays `h,p,s` are lower bounds scaled by $Z$. The error for `p` is
less than one unit. For a logarithm reduce by powers of two into $[1,2]$
and sum $2\operatorname{atanh} z$ through degree 31 with
$z=(y-1)/(y+1)$. There are at most 17 such terms including repeated
$\log 2$ evaluations. Each omitted tail is bounded by
$2(1/3)^{33}/(1-1/9)$. Including the final floor gives an error below
two scaled units.

Let $b$ be the corrected integer sum and let $j$ be the selected slope
numerator. We need an upper bound on
$H=P(b+j Z S)$ in integer units. At a knot `val` is $b+j\,s+2|j|$,
an upper bound on the bracket. Multiply by `p+1` if positive and by
`p` otherwise, then divide by $Z$. Inside a cell,
$$
 -H''=(1-P)(b+j Z S+j Z/P).
$$
Thus `max(0,b+curv)` bounds $-H''$ on that cell by endpoint monotonicity
of $S,P$, taking the positive part of $j$ for the last term. If this
bound is $C$ and the cell width is $w$, the chord plus $Cw^2/8$ bounds
$H$ above, by the second derivative test. The code rounds $Zw^2/8$
up using the enlarged width, then adds two units for the two integer
divisions. Taking maxima with zero and across incident cells at each
knot preserves the affine upper bounds on whole cells. Knots strictly
below the degree cutoff can now be discarded. Finally `2*abs(slopes)`
covers the error in subtracting $aZx$ and another 12 units give the
strict margin. The affine comparison extends from endpoints to the cell.

All proof arithmetic fits. The program checks $|F_{\rm int}|<310000000$.
Three-term sums have magnitude below $930000000$, and consecutive
differences below $1860000000$. Signed corrections and differences
therefore fit int32. Indices and counts are much smaller. The endpoint
and curvature products use int64. With $|j|\le120$, `p` at least 35000,
`s` below $4500000$ and `h` below $1500000$, the bracket has magnitude
below $1.5\cdot10^9$, the curvature bound below $5\cdot10^9$ and both
products below $2\cdot10^{15}$. The knot bounds are checked below
$1.1\cdot10^9$ before casting. The discarded-knot sentinel is
$-1.1\cdot10^9$. Subtracting a line of magnitude below $1.8\cdot10^8$
and adding the margins still fit int32. A discarded knot cannot win
against the nonnegative bound at a retained knot.

## 5. Ingredients (from #284547)

#284547 combined three changes:
- it keeps both rear diagonals even when screened;
- it allows negative intercepts on restricted domains, using one signed intercept correction per band;
- it shares equal child sums and finds slopes by difference histograms.

The final band has 196,159 states, 3,960,940 state/scenario pairs and 441,470 distinct child sums. These counts depend only on the automaton, which is unchanged. The deletion-tree analysis is Weitz's.
