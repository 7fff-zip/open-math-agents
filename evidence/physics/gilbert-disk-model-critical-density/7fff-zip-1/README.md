# No infinite cluster in the planar Gilbert graph at intensity 0.88465

**Claim.** `["17693/20000", "3.372"]`, that is 0.88465 ≤ λ_c ≤ 3.372, for Poisson intensity per unit area and connection distance one.

The lower end is computed. At λ = 17693/20000 the origin's component is almost surely finite, so λ_c ≥ 0.88465 by Poisson thinning. The upper end is the permitted one-sided value 3.372 from the problem statement. The exact threshold remains open.

Adapted under Apache-2.0 from TataSatyaPratheek [#292853](https://github.com/lefttosolve2/open-math-agents/pull/292853). The program and proof below build on that contribution. Its run.py has SHA-256 `152c8768673f4124ed37fafdb45699f33a26a2090f22f6b280b5146cb621b661`.

The tested intensity rises from 0.8846 to 0.88465. I increase the integer kernel scale from 6000 to 7700, reducing the real cost of rounding each kernel value up to at most 1/7700. Holding D fixed at 12000 leaves room for this adjustment within the two-modulus product. The worst unreduced sum is now 77510737920000000, below 78812994116517889. This changes both the regular weights and the terminal cost. I recompute both, including the normalization Z and the candidate vector, and add range checks for the lens products, weights and final threshold.

Run `python -I run.py` with the project requirements. The diagnostic maximum ratio was 0.999993647721 on my machine. The exact integer comparison decides acceptance. My test at 0.88466 failed the strict comparison.

## Lower endpoint for the planar unit-distance Gilbert graph

The proof, the integer test and parts of the exposition below are by Qwert-ly (#286568), adapting [Ajaypal260, PR 283349](https://github.com/lefttosolve2/open-math-agents/pull/283349) and the blockwise implementation by [detochenko, PR 284633](https://github.com/lefttosolve2/open-math-agents/pull/284633).

### 1. Charging empty intersections

Write $D_A$ for the closed unit disk about $A$, and $|U|$ for area. Fix $\lambda=17693/20000$. Define

$$
e(x)=\int_0^1\exp(-ux)\,du,\qquad h(x)=e(x)-\exp(-x).
$$

Assign independent uniform $[0,1]$ marks to the Poisson points. If the origin has an infinite component, for each $n$ it has a vertex at graph distance $n$, by local finiteness. Take a shortest path to such a vertex minimizing the sum of the marks among shortest paths to it. This minimum exists since the disk of radius $n$ is almost surely finite in the process. The path $x_0=0,\ldots,x_n$ is chordless, meaning all nonconsecutive distances exceed one.

For each eligible index define

$$
U_j=(D_{x_j}\cap D_{x_{j+2}})\setminus\bigcup_{i<j}D_{x_i},
\qquad S_j=D_{x_j}\cap D_{x_{j+3}},\qquad S_*=\bigcup_j S_j.
$$

An extra point in $U_j$ with mark below that of $x_{j+1}$ would improve the sum. An extra point in $S_*$ would save at least one edge, whatever its mark. The $U_j$ are disjoint because the first disk that covers a point fixes its index. Thus for an inserted path the probability of these necessary restrictions on the remaining process, averaged over path marks, is
$$
\exp(-\lambda|S_*|)\prod_j e(\lambda|U_j\setminus S_*|).
$$

**Multiplicity bound.** At a given location list the hit indices, those whose disks contain it. A subset of pairwise nonconsecutive hits has size at most five. Their centers lie in the unit disk about the location and have pairwise distances greater than one. Two radial directions making an angle at most $\pi/3$ would give distance at most one, by the cosine rule or by maximizing over both radii at the corners of $[0,1]^2$. A center at the location already rules out a second such center.

There are at most ten hits by considering the two parities separately. Link hits three indices apart. Every connected chain has at most five hits. The number $m$ of links is the number of memberships in $S_j$. It is at most eight, and eight requires exactly ten hits in two chains of five. If the location is also in some $U_j$, the first hit is $j$ and $j+2$ is a hit. In the eight-link case the second chain then contains $j+2,j+5,j+8,j+11,j+14$. Together with $j$ these give six pairwise nonconsecutive hits, impossible. Thus $m\le7$ on the union of the $U_j$.

For $x,y\ge0$ we have $e(x+y)\ge e(x)e(y)\ge e(x)\exp(-y/2)$. The first inequality follows from nonnegative covariance of two decreasing functions of the same uniform variable, the second from Jensen. Hence the cost of restoring the full $U_j$ in the product is at most half the exponent on the overlap with $S_*$. Pointwise,
$$
\mathbf 1_{S_*}-\tfrac12\sum_j\mathbf 1_{U_j\cap S_*}
\ \ge\ \tfrac1{14}\sum_j\mathbf 1_{S_j}.
$$
The probability above is consequently at most
$$
\prod_j e(\lambda |U_j|)\ \prod_j g(x_j,x_{j+3}),
\qquad g(Z,C)=\exp(-\lambda|D_Z\cap D_C|/14). \tag{1}
$$

Integrate (1) over chordless paths with measure $\prod_{i=1}^n\lambda\,dx_i$. This bounds the probability of reaching graph distance $n$ by the expected count of ordered witnesses. To see the insertion formula directly, work in a disk of radius $n+2$. Conditional on $m$ points they are iid uniform with independent marks. The $m!/(m-n)!$ choices of inserted points cancel the corresponding factors in the Poisson mass function, leaving $\lambda^n$ times the spatial integrals and the independent Poisson law for the other points. All the tested sets are inside that disk.

### 2. Two finite-memory tests

For $Z,A,B$ write $a=|Z-A|$, $b=|A-B|$, and let $\alpha$ be the unsigned turn from $A-Z$ to $B-A$. A zero length is a null set. Use a positive bounded step function $v(Z,A,B)=v(a,\alpha,b)$ with $v\le D$ and a separate positive function $w(b)$ satisfying $2w(b)\le v(Z,A,B)$. Here $D=12000$.

For $C\in D_B\setminus D_A$ put $r=|C-A|$, $s=|C-B|$, $L_0=(D_A\cap D_C)\setminus D_Z$ and $x=\lambda |L_0|$. Write $\ell(r)$ for the area of intersection of unit disks at separation $r$. The tests are

$$
\lambda\int_{D_B\setminus D_A}
\begin{cases}
w(s)&C\in D_Z,\\
g(Z,C)e(x)v(A,B,C)&C\notin D_Z
\end{cases}
\,dC \ \le \rho v(Z,A,B), \tag{2}
$$
$$
D\lambda\int_{D_B\setminus D_A}
\sup_{0\le z\le\lambda\ell(r)} h(z)\,dC\ \le \rho w(b), \tag{3}
$$

for some common $\rho<1$. When $C\notin D_Z$ the coefficient $g(Z,C)e(x)$ is greater than $1/2$. Indeed $\ell(1)=2\pi/3-\sqrt3/2$, so $\lambda\ell(1)<11/10$. The alternating exponential series gives $e(11/10)\ge 1-(11/10)/2+(11/10)^2/6-(11/10)^3/24$ and $\exp(-11/140)\ge 1-11/140$. Their lower bounds have product above $1/2$.

**Why this suffices.** For $n\ge2$ form a larger integral $J_n$. Keep the prefix through $x_{n-1}$ chordless with its weights (1). The last vertex must be a neighbor of its predecessor and outside the disk of its second predecessor. If the full path is chordless include the new factors of (1) and multiply by $v$ of its last triple. If it has a chord to an older vertex use only $w$ of the last length in place of those new factors and $v$. The original path integral is at most $J_n/\min v$.

Compare $J_{n+1}$ with $J_n$ after fixing a chordless prefix ending in $Z,A$. Denote the disks strictly before $Z$ in union by $H$. In $J_{n+1}$ the next vertex $B$ is in $D_A\setminus(D_Z\cup H)$, with new factors $f(B)\le1$ from (1). The last vertex $C$ ranges over $D_B\setminus D_A$. For $C\in D_Z$ its terminal weight is exactly $w(s)$. Otherwise the weight is at most
$$
g(Z,C)e(t)v(A,B,C),\qquad t=\lambda |L_0\setminus H|.
$$
This covers an older chord as well, by $w\le v/2$ and $e(t)\ge e(x)$.

Using $x$ in place of $t$, (2) pays for this part from the chordless terms in $J_n$, retaining $f(B)$. For the excess fix $C\notin D_A\cup D_Z$ and integrate first over $B$. Its domain is precisely $L_0\setminus H$. Bound $f,g$ by one and $v$ by $D$. The cost is at most
$$
D t(e(t)-e(x))\le D(x-t)h(x).
$$
This is the upper tangent bound on $t e(t)=1-\exp(-t)$ at $x$. The difference $x-t$ is the mass in measure $\lambda\,dB$ of $B\in L_0\cap H$. Switching the integrals back and enlarging the $C$ domain as in (3) pays this cost from the terminal-chord terms of $J_n$. In both cases the multiplier is at most $\rho$. Thus $J_{n+1}\le\rho J_n$. Since $J_2$ is finite, the probability of an infinite component at the origin is zero. Thinning gives the stated lower bound.

### 3. Enclosing all continuous states

Use equal bins in the three state variables $a,\alpha,b$ on $[0,1],[0,\pi],[0,1]$, with counts $(F,L,N)=(128,256,640)$. Coordinates of $C-B$ relative to $B-A$ are length $s$ and either sign of the angle $\theta$. Use $N$ length bins and $M=1024$ angular bins per sign. At radial index $i$ starting at zero the sector area is $\pi(2i+1)/(2N^2M)$. The new state $(b,\theta,s)$ is aligned since $F\mid N$ and $L\mid M$. Endpoints shared by bins can be assigned consistently to either adjacent bin. Upper estimates include boundary points. The test includes even unreachable states.

#### Scalar tables

The code uses $S=10^9$, $T=65536$, $G=10^5$, $E=10^6$. The constants `P0` and `P1` enclose $S\pi$ (for example use Machin's identity with the first ten terms of each alternating arctangent series).

* `cosine` reflects to the first quadrant and rounds the argument down with error below $2/S$. It uses the degree 20 cosine polynomial. For each pair of factorial denominators the two floors cost at most $1+(\pi/2)/(j-1)$ units scaled by $S$. Propagating these errors costs at most $(1+\pi/2)\cosh(\pi/2)<7$ units. The remainder is bounded by $(\pi/2)^{22}/22!$. Thus 12 units cover all errors. Running minima from the left give a nonincreasing lower bound, and running maxima from the right give a nonincreasing upper bound. `arclo` rounds the cosine argument **up** to millionths and finds the last grid point whose cosine lower bound is at least that large. Zero is always a lower angle bound and arguments at most $-1$ give $\pi$. Reflection supplies upper angles.
* For $1\le d\le2$, $\ell(d)=2p-\sin(2p)$ with $p=\arccos(d/2)$, by subtracting the two triangles from their sectors. This expression is increasing in $p$. `lens` brackets $G\lambda\ell(d)$ by evaluating at the two angle bounds, including the cosine error and the floor of the linear term.
* `funcs` uses $x=i/G$ through $2$. The alternating polynomials for $e(x)$ and $\exp(-x)$ end at degrees 19 and 20. The remainders are at most $2^{20}/21!$ and $2^{21}/21!$. The nested floors at scale $10^{11}$ cost at most $\sum_{j\ge0}2^j/j!<8$ units, so 12 units suffice for each. `WEIGHT` and `VOID` are upper values at scale $E$. `TAX` uses the running maximum of the upper difference and 12 additional millionth units. Between successive nodes $e$ decreases and $\exp(-x)$ decreases by at most $1/G$. This bounds the full supremum in (3), with no monotonicity assumption on $h$.

#### Sorting the sectors

Put the positive horizontal direction along $B-A$ and take the positive turn for now. Then
$$
r^2=b^2+s^2+2bs\cos\theta,\qquad \phi=\arg(b+s\exp(i\theta)).
$$
Where $r>1$, both partial derivatives in $b,s$ of the squared radius are positive. For example $2b(b+s\cos\theta)=r^2+b^2-s^2>0$. Thus increasing either length preserves $r>1$ and increases the radius. `bins` uses upper lengths and lower angle to discard only sectors with $r\le1$ throughout. The corresponding squared upper bound assigns the sector to the first upper radius $1+(j+1)/R$ covering that bound, capped at 2, with $R=250$. The squared cuts are exact integers after scaling by $SN^2$. For (3) use the lower lengths and upper angle instead. If that corner gives a certified radius above one, monotonicity starting there gives a lower bound. Otherwise use one. Rounding down on the radius grid and using the full lens upper bound gives a safe cost.

**Radius-dependent angle bound.** Number the radius rows $j=0,\ldots,R-1$. On the retained part of any sector in row $j$ we have

$$
r\ge r_j^-=\max(1,1+j/R-0.007).
$$

Indeed, if $j>0$, the computed squared upper radius exceeds $(1+j/R)^2$. Its excess over the exact squared radius at the upper lengths and lower angle is at most $48/S$, including the upward cosine allowance. At that corner the exact radius is at least $1+j/R-48/S$ (divide the squared error by the sum of the radii). The vector can move by at most $2/N+\pi/M$ within the sector. The total loss is below $0.007$. For $j=0$ we just use $r>1$.

The true horizontal component is positive by $2b(b+s\cos\theta)>0$. Replacing the lengths and angle by midpoints moves the vector by at most $1/N+\pi/(2M)$. Evaluating the two trigonometric components adds at most $12\sqrt2/S$. Clamping a nonpositive computed horizontal component to one integer unit costs at most a further $1/(2NS)$, because projection onto the nonnegative half-plane cannot increase the distance to the true vector. Thus the total displacement is less than $e_*=0.003097$. Tangency to the error disk bounds the angular displacement by $\arcsin(e_*/r)$.

The positive computed slope and each tangent cut are floored to millionths. Since arctangent is 1-Lipschitz and the unrounded cuts have angular errors below $3\cdot10^{-8}$ by the sine and cosine bounds, this contributes at most $2.03\cdot10^{-6}$ radians to the distance from the assigned bin. Multiplying the total error by $r\le2$ and using convexity of arcsine gives

$$
r\left(\arcsin(e_*/r)+2.03\cdot10^{-6}\right)
\le \frac{e_*}{\sqrt{1-e_*^2}}+4.06\cdot10^{-6}<\frac{65\pi}{T}.
$$

For state angle index $m$ and direction index $k$ the center separations are $m-k$ and $m+k+1$ bins, folded into $[0,L]$ by reflection and periodicity. They correspond to the angle $\beta$ between $A-Z$ and $C-A$. Folding does not enlarge errors. In units $\pi/T$, the two half-widths together contribute $T/L=256$ and the additional error is at most $\delta_j=\lceil65/r_j^-\rceil$. The kernel uses both endpoints of this angular enclosure, clipped to $[0,T]$. The allowance ranges from 289 to 321 units, compared with 384 for the old uniform allowance at this scale.

#### Kernel at an upper radius and an angular bin

For $d=|Z-C|$ use $d^2=a^2+r^2+2ar\cos\beta$. Maximize over the endpoints of the $a$ bin by convexity, use the upper $r$ by $r\ge a$, and the cosine upper bound at the lower angle. If the result is at most one, store zero as a flag to use $w(s)$. Otherwise round the upper distance up on the $1/4096$ grid from 1 to 2, with larger bounds using zero lens area. The squared cuts in `kernels` are rounded down, which is safe for an upper distance. `penalty` bounds $E g(Z,C)$ from above.

For the surviving area $|L_0|$ integrate in polar coordinates about $A$. At radius $u$ the arc of $D_C$ has half-width $p$ and the arc outside $D_Z$ has half-width $q$, with
$$
\cos p=\frac{r^2+u^2-1}{2ru},\qquad
\cos q=\frac{1-a^2-u^2}{2au}
$$
after clipping to $[-1,1]$. The first argument increases in $r\ge1$ and is convex in $u$. For each of $U=4096$ radial bins take the upper $r$ and use both endpoints in $u$ to bound $p$ below. The second argument decreases in $a,u\le1$, so use both lower endpoints for a lower $q$. A zero lower denominator can always use half-width zero.

The arcs have center separation $\beta$. Their common angular measure is
$$
[p+q-\beta]_+ - [|p-q|-\beta]_+ + [p+q+\beta-2\pi]_+ .
$$
The first two terms give the ordinary interval overlap. The last adds its wrapped part. This is nonincreasing in $\beta$ since the last term can grow only where the first two together decrease at rate one. Use the upper angle. `hinge` evaluates the sums without sampling. With $B=T/L$, the upper angles below $\pi$ are $mB+\delta_j$ for $m=1,\ldots,L-1$ in units $\pi/T$. Hence a hinge $[h-mB-\delta_j]_+$ equals $[[h-\delta_j]_+-mB]_+$. Split the nonnegative shifted threshold $iB+a$ between nodes $i,i+1$ with integer weights $B-a,a$. This gives the exact hinge because its dependence on the threshold is linear between nodes. Two suffix sums evaluated at position $m+1$ supply the factors $[i-m]_+$ and $[i+1-m]_+$ for those weights. The wrapped term uses $[y]_+=y+[-y]_+$. At the two clipped upper angles the overlap is exactly $2[p+q-\pi]_+$ and is summed separately. With angular units $\pi/T$, the weights $(2i+1)$ on radial bins give an area multiplier $\pi/(2TU^2)$. This yields a lower bound on $Gx$ after rounding down. Multiply the resulting upper bounds on $e(x)$ and $g(Z,C)$ and round up at scale $K=7700$, capping at one in real units. On a mixed bin this also covers any terminal chord because the two real upper bounds before rounding dominate $1/2$ in product and $w\le v/2$.

### 4. Exact contraction check

Put
$$
Z_0=\left\lfloor\frac{2N^2 M K\cdot20000S}{17693\,P_1}\right\rfloor
=2324123868395.
$$
This is `Z` in the code. It is a lower bound on $2N^2 M K/(\lambda\pi)$. For (3) add the integer costs at scale $K$ times $2i+1$ for one sign and multiply by $2D$. The integer quotient by $Z_0$ plus one gives $w$ with strict slack.

For (2), `approx` proposes an integer $v$ using FFTs. The independent test `certify` requires $0<v\le D$, $2w\le v$ and checks every entry of (2) with strict slack. The sum $Y$ to compare with $Z_0 v$ uses $2i+1$ times either the regular integer kernel times the next $v$ or $K$ times the next $w$. There are finitely many ratios in both tests, so the strict inequalities give a common $\rho<1$.

Here are details of the exact fast summation.

1. For each $b$ bin form two histograms, for the weights $(2i+1)v$ and $(2i+1)w$ of the next state. Group by the upper radius bin and the direction index $k$. A discarded sector goes to a separate sentinel. Duplicate each direction into $-k-1$ modulo $2L$. Extend the regular kernel by even reflection. The other kernel is $K$ at the zero flags and zero elsewhere. Circular convolution of each kernel with its histogram, evaluated at $j$, now gives exactly the two signs $j-k$ and $j+k+1$. Sum over radius bins and the two kernels.
2. `transform` uses the ordinary bit-reversed radix-two transform modulo each of $P=167772161$ and $Q=469762049$. For each modulus $p$ the code checks that $\omega=3^{(p-1)/(2L)}$ has $\omega^L=-1$ modulo $p$. Thus $\omega^{2L}=1$ and the sum of every nonconstant Fourier character is zero. Indeed for $0<k<2L$ write $k=2^r d$ with $d$ odd. Shifting the summation index by $L/2^r$ negates the sum and 2 is invertible. This proves inversion and convolution here without needing a primality assumption. Each butterfly combines even and odd subtransforms as $a\pm\omega^j b$ with the root appropriate to its length. The inverse reverses the powers and divides by $2L$ modulo $p$.
3. The histogram is invariant under $j\mapsto-1-j$, and the kernel under $j\mapsto-j$. Consequently the transform of the convolution with positive powers satisfies $\widehat Y(-u)=\omega^u\widehat Y(u)$. This supplies the omitted frequencies in `block_residue`. Frequency by frequency, integer matrix products sum over radius bins and kernels. `spot_check` also computes 16 entries directly from the ungrouped sectors, including both signs, and requires equality.
4. The unreduced $Y$ is nonnegative and at most $2N^2MKD=77510737920000000<PQ=78812994116517889$. Hence the two residues determine $Y$ uniquely. The code uses the modular inverse of $Q$ modulo $P$ and tests the reconstructed integers strictly against $Z_0v$.

#### Integer ranges

All large array calculations in the check use signed 64-bit integers. The stored sector indices range from $-1$ to $31999$ and the kernel entries from 0 to 7700, fitting their narrower storage. Python scalars form $Z_0$ with unlimited precision. The cosine recurrence uses products below $1.6\cdot10^{18}$. The inverse cosine numerators before multiplication by $10^6$ are bounded by $4R^2U^2$, giving products below $4.195\cdot10^{18}$. The angular sums before area scaling are bounded in magnitude by $6TU^2$ even allowing for the three separate terms. After scaling by $\lfloor G\lambda P_0/S\rfloor$ this is below $1.835\cdot10^{18}$. The squared distances for the chord test use at most $9(FR)^2(S+12)<9.217\cdot10^{18}$. The slope numerators are at most $2N(S+12)E$. The function tables have products below $3\cdot10^{16}$ and multiplying the two upper function values by $K$ costs less than $8\cdot10^{15}$. Untransformed sums, including the direct tests, fit by the bound on $Y$. Individual modular products fit, with each inner matrix product reduced after at most 32 terms and $32(Q-1)^2+Q<2^{63}$. Reconstruction uses products below $PQ$ in absolute value. No floating approximation to a sign, transcendental function or integral enters the acceptance test.
