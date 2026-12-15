# Burrau's three-body orbit and its entire syzygy sequence

**The escape indicator is 1.** There is no collision for any $t\ge0$. The body of mass 3 escapes permanently and the bodies of masses 4 and 5 stay in a bounded binary.

A syzygy is an instant when all three bodies are collinear. Write the **mass of the middle body** at each successive syzygy. For this initial condition the full forward word, with spaces for readability, is

```text
5435453453 5453453545 3543545345 5345353535 4354534545 454545453 (54) repeating
```

The first 59 symbols are the shortest preperiod. The mass 3 is in the middle exactly **15 times**. Its last occurrence is syzygy 59, in the closed interval
$$
[59.41977786713077851,\ 59.41977786713077852].
$$
Every syzygy is transverse. In particular there are infinitely many collinearities even after escape has become irreversible.

Run `python3 -I run.py` for the Boolean certificate. The optional switch `--events` prints the 89 finite-time events through $T=72$ as integer triples giving lower time numerator, upper time numerator and middle mass. Divide both time numerators by $10^{17}$. The final line still gives the interval for the question. The computation checks the printed word and the last mass-3 event against the output of the event monitor.

The finite integration has 6,057 steps. It uses $S=2^{328}$, degree $N=82$ in the position calculation and degree $m=26$ in the sensitivity calculation. At $T=72$ the outer distance exceeds 33.23 and its radial speed exceeds 2.32. The tail argument below proves an inner separation strictly between $1/200$ and $9/8$ for all $t\ge72$. The code uses integer arithmetic and rational intervals, with no imported event times or trajectory file.
## Sources and scope

The initial configuration is due to Burrau. The numerical escape scenario is discussed in [Szebehely and Peters (1967)](https://adsabs.harvard.edu/pdf/1967AJ.....72..876S). Earlier project proofs of escape include [#274744](https://github.com/lefttosolve2/open-math-agents/pull/274744) and [#285602](https://github.com/lefttosolve2/open-math-agents/pull/285602). The latter also treats scattering data and the limiting binary phase.

I adapted the physical-time integrator from [@mikkolaaks0's program](https://github.com/lefttosolve2/open-math-agents/blob/7d7a6e3b959f8ae03946917ddee775de032a1970/evidence/physics/pythagorean-three-body-problem-escape-proof/mikkolaaks0-1/run.py), SHA-256 `0e743aa6e376ee58c9477f55287e65d3542fabbfc1a915959b85eae285212e1c`, which builds on [@sennsennsennshuu's code](https://github.com/lefttosolve2/open-math-agents/blob/531eff0ecf40d469f2f1912e16ce1f8cc55eb554/evidence/physics/pythagorean-three-body-problem-escape-proof/sennsennsennshuu-1/run.py). Copyright 2026 Guillaume Baud and the Left to Solve contributors, Apache License 2.0. The program retains the credits and marks changes. The new part is the proof of the entire collinearity sequence, using enclosures in the interiors of the steps, the event order, and the infinite continuation by the relative angle. I use the escape test of #285602 with a stronger angular momentum margin. No numerical trajectory or list of events is supplied as input.

## Physical equations

Use $u=q_1-q_3$, $r=q_2-q_3$, $Y=(u,r)$ and $F(p)=p/|p|^3$. Subtracting the acceleration of the third body gives
$$
\ddot Y=a(Y)=(-8F(u)-4F(r)-4F(u-r),\ -3F(u)-9F(r)+3F(u-r)).
$$
Initially $u=(0,4)$, $r=(-3,0)$ and both velocities vanish. The mass centre remains zero, so $q_3=-(3u+4r)/12$. The three pair distances are $|u|,|r|,|u-r|$. The signed double area is $C=u\times r=u_xr_y-u_yr_x$. Initially it equals 12.

## Certifying every event

On each time step of length $h$ let $z\in[0,1]$ be the fractional time. Primes in the finite calculation denote differentiation in $z$. The integration proof below supplies the polynomial $P$, a coordinate error bound $\rho$ and a derivative error bound $2\rho$ **on the whole step**. In `Collinearities.check` the coarse test ranges each coordinate by its constant term plus or minus the sum of absolute nonconstant coefficients and $\rho$. If the area interval avoids zero there is no event.

For the other steps recursively bisect the interval. On $[a/D,b/D]$ use downward integer Horner at $a/D$. A degree $n$ polynomial incurs at most $n$ grid units of downward error since $0\le a/D\le1$. For a coefficient list $c_i$ the variation is bounded by
$$
 \frac{b-a}{D}\sum_i i |c_i|.
$$
Add the position error, or apply the same procedure to the differentiated list and add the derivative error. All products use the minimum and maximum of the four endpoint products. Thus we can enclose $C$ and $C'=u'\times r+u\times r'$.

An interval with area of fixed strict sign needs no further work. Otherwise, when the derivative has fixed strict sign, check the two endpoint signs. Equal signs exclude a root. Opposite signs imply exactly one root and prove it transverse. In the remaining case bisect and repeat, processing left before right. The code checks sign continuity between all pieces. Any uncertain boundary, inconclusive depth cutoff or inconsistent sign aborts the run.

For each unique root, bisect its bracket while retaining two definite opposite signs until its physical width is at most $10^{-18}$. Rounding outward to a $10^{-17}$ grid yields disjoint closed intervals of width at most $2\cdot10^{-17}$. On that small bracket the following sufficient tests identify the middle body at the root.

| Strictly negative inner product | Mass in the middle |
|---|---:|
| $u\cdot r$ | 5 |
| $u\cdot(u-r)$ | 3 |
| $r\cdot(r-u)$ | 4 |

The two vectors at the indicated body point in opposite directions at collinearity. The positive distance bounds rule out coincidences. Every event must pass one of these tests.

## Finite integration and its error bounds

State quantities and physical time are stored as integers in units $1/S$. The variational grid is $1/U$ with $U=2^{144}$. The checkpoint arithmetic uses rational intervals rounded outwards on a $2^{-176}$ grid. In the equations below grid denominators are understood. Scalar lengths in the plane are Euclidean. For error vectors use the maximum absolute coordinate, for matrices the maximum absolute row sum. The integer time-step formula only proposes a step.

### Residuals of the computed polynomials

For polynomials use $\|p\|_1=\sum_i|p_i|$ and $T_k(p,g)=\sum_{i+j>k}|p_i||g_j|$. The latter bounds the error of truncating their product on $[0,1]$ and is computed by suffix sums. `center` starts with the current position centre and the scaled velocity centre rounded down as linear coefficient. For each of the three edge polynomials $p$ use $Q=p\cdot p$ and $q=Q_0$. The test on the nonconstant coefficient norm including the product tails implies $q/2\le Q(z)\le3q/2$.

For $\nu=3,5$ approximate $Q^{-\nu/2}$ by $G$. Its constant coefficient is rounded down by integer square root. At order $i$ solve for the new coefficient to cancel degree $i-1$ in $D=2QG'+\nu Q'G$. The coefficient is
$$
 2iqG_i+\sum_{j=1}^i(2i+(\nu-2)j)Q_jG_{i-j}.
$$
Rounding gives an error at most $2iq/S$ up to the last computed $i=k$. Above $k$ each multiplier is at most $\nu i$. Integrating absolute monomials therefore gives $\int_0^1|D|\le2kq/S+\nu T_k(Q,G)$. The tail includes the uncomputed part of $Q$ times $\|G\|_1$. Since $(Q^{\nu/2}G)'=Q^{\nu/2-1}D/2$, the range of $Q$ and $3^{5/2}<16$ give the uniform error
$$
 E_G=16\big((1+2k)/S+\nu T_k(Q,G)/q\big).
$$

For the degree $N$ position polynomial, use $\nu=3,k=N-2$. Each force component has error at most $\|p_j\|_1 E_G+T_k(p_j,G)$. Multiplication by $16h^2$ covers the absolute weights of the acceleration. Downward rounding of the integrated coefficients adds at most $N^3/S$ to the second derivative residual. This gives `defect`, written $\delta$, bounding $\|P''-h^2a(P)\|_\infty$.

For $A=h^2Da(P)$ use $DF(p)=(QI-3pp^T)Q^{-5/2}$, $\nu=5,k=m-2$ with $m$ the sensitivity degree. If $B$ is a truncated numerator and $b_*$ bounds its omitted coefficient norm, the loss before scaling is at most
$$
 (\|B\|_1+b_*)E_G+T_k(B,G)+b_*\|G\|_1 .
$$
Multiply by $h^2$, add $(k+1)/U$ for coefficient rounding and use absolute row weight 40 for the two coordinates and the difference edge. Call the resulting matrix error $\epsilon$, with computed matrix polynomial $\widetilde A$. For the variational approximation $W$ use $W_0=[I,0]$, $W_1=[0,I]$ and solve $W''=\widetilde A W$ through degree $m-2$ rounding down. The residual bound for $\|W''-AW\|_\infty$ is
$$
 \eta=8m^3/U+\epsilon\sum_j\|W_j\|_\infty+
 \sum_{i+j>m-2}\|\widetilde A_i\|_\infty\|W_j\|_\infty .
$$
There are eight columns contributing rounding errors.

### Interior and endpoint bounds

Write $Z=Y-P$. Let $e_0$ be the largest starting position radius and $e_1$ the largest starting velocity radius multiplied by $h$ and rounded up. Put
$$
 \rho=2(e_0+e_1+1/S+\delta).
$$
Round the minimum $\sqrt{q/2}$ for the edges down to $d$, and $7d/8$ down to $b$. The checks are $b>0$, $4\rho<d-b$ and $60h^2\le b^3$. As long as $\|Z\|_\infty\le\rho$ each edge displacement is at most $2\sqrt2\rho$, so the segment from polynomial to true configuration has distances above $b$. The Euclidean operator norm of $DF$ is at most $2/b^3$ and its maximum row sum at most $3/b^3$. With acceleration weights at most 20 including the difference edge this implies $h^2\|Da\|_\infty\le1$.

Two integrations bound the error by $e_0+e_1+1/S+(\delta+\rho)/2<\rho$, excluding a first exit. Bounded accelerations ensure continuation. One integration also gives $\|Z'\|_\infty\le e_1+1/S+\delta+\rho<2\rho$, justifying the event monitor.

For starting deviations $(z_0,\dot z_0)$ let $\xi=(z_0,h\dot z_0)$ and $B=Z-W\xi$. Then $B(0)=0$ and $\|B'(0)\|_\infty\le1/S$. The nonlinear remainder for the scaled acceleration is at most $1536h^2\rho^2/b^4$. Differentiation gives $|D^2F(p)[v,v]|\le24|v|^2/|p|^4$, and Taylor's formula contributes the factor $1/2$ with squared edge displacement at most $8\rho^2$ and force weight 16. Thus $\|B''-AB\|_\infty\le\lambda-1/S$ for
$$
 \lambda=1/S+\delta+1536h^2\rho^2/b^4+\eta\max(e_0,e_1).
$$
Integrating gives $\sup\|B\|_\infty\le2\lambda$ and $\sup\|B'\|_\infty\le3\lambda$. Convert the transfer back to physical time by multiplying velocity columns by $h$ and dividing derivative rows by $h$. Add $1/S$ for the velocity centre rounding and the sum of starting radii divided by $U$ per row for matrix rounding.

Each block represents a signed transfer $z_j=M z_i+\epsilon_{ij}$ with componentwise absolute errors bounded by $e$. For successive blocks with matrices $M_L,M_R$ and input box $b_i$, the rounded matrix product has error bound
$$
 e_R+|M_R|e_L+\mathbf 1\sum_k(b_i)_k/U.
$$
This uses the actual known input box to account for matrix rounding. `append_block` stores a ring of the latest $2^j$ transfers of length $2^j$ at each level, so the oldest at that level abuts the current suffix. Intersect the boxes from all available suffix lengths at the same endpoint, then use that box for the next step. The initial data have zero radius.

## Escape and the infinite word

Return to physical derivatives. Put $R=u-4r/9$, $X=|R|$, $s=|r|$, $w=\dot X$, $H=|\dot r|^2/2-9/s$, $J=r\times\dot r$ and $L=R\times\dot R$. Conservation of total angular momentum gives $20J/9+9L/4=0$. In these coordinates
$$
\ddot r=-9F(r)+3(F(R-5r/9)-F(R+4r/9)),\qquad
\ddot R=-(16/3)F(R-5r/9)-(20/3)F(R+4r/9).
$$

Continue from $T=72$ while $H<-8$ and $w>2$. Then $s<9/8=a$ and $s^2|\dot r|^2\le18s-16s^2\le81/16$. The displaced outer arguments and their joining segment stay at radius at least $X-5/8$. The inner perturbation $g=\ddot r+9F(r)$ is bounded by $6s/(X-5/8)^3$. Thus
$$
|\dot H|\le (27/2)/(X-5/8)^3,\qquad
|\dot J|\le(9/2)s^2/(X-5/8)^3.
$$
For the second inequality use $r\times DF(p)r$, where only the projection on $p/|p|$ contributes and the absolute product of the parallel and perpendicular components of $r$ is at most $s^2/2$.

Since $\dot w\ge-12/(X-5/8)^2$, integrating $d(w^2)/dX=2\dot w$ gives $w^2\ge w(T)^2-24/D$, where $D=X(T)-5/8$. The integral of $(X-5/8)^{-3}$ is at most $1/(4D^2)$ up to any time in this continuation. The program checks
$$
X(T)>18,\quad w(T)>2,\quad w(T)^2-24/D>4,\quad
H(T)+27/(8D^2)<-8,\quad J(T)+9a^2/(8D^2)<-3/10.
$$
The strict inequalities rule out a first exit. Also $18s\ge J^2$ gives $s>1/200$. All pair distances stay positive, the binary speed is bounded and the outer acceleration has an integrable bound. Hence there is no finite termination. The outer distance grows at least as $X(T)+2(t-T)$ while $s<9/8$. This proves the requested escape and absence of collisions.

Let $\theta$ be a continuous lift of $\arg r-\arg R$. Now $L=-80J/81>0$, so
$$
 \dot\theta=J/s^2-L/X^2<-32/135 .
$$
All multiples of $\pi$ below the current value are crossed exactly once. The sine has the sign of $R\times r=C$. If it is positive the next crossing is aligned and the middle mass is 4. If negative the next crossing is anti-aligned and the middle mass is 5. This uses $u=R+4r/9$ and $X>18>s$. Thus the remaining syzygies alternate indefinitely. The code strips from the finite word every final digit already agreeing with that backwards continuation. This gives the shortest preperiod since a periodic continuation that eventually alternates must alternate throughout.
