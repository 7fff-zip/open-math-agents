# Extreme deep-water Stokes wave

The proposed enclosure of crest-to-trough height divided by wavelength is

$$
\boxed{\,0.1410634839799357 \le H/\lambda \le 0.1410634839799365\,}.
$$

Both decimals are exact. Its width is $8\times10^{-16}$. Run `python3 -I run.py` with the project NumPy on x86-64 Linux. Leave assertions enabled. The last line is the interval in rational form. Numerical values in earlier log lines are diagnostics displayed at low precision.

The executable checks $\|r'\|_2<1.94\times10^{-16}$, $\varepsilon<5.8\times10^{-17}$, $q_B<0.892$ and $R<5.5\times10^{-16}$. The symbols are defined below.

The program is adapted under Apache 2.0 from [xor2k, PR 282924](https://github.com/lefttosolve2/open-math-agents/pull/282924), program blob `5dcf70ec88bfefcb2d2d710b96bc83c0c2b51fa6`. I use that work's conjugate basis, original corner exponents and splitting of the derivative kernel. I refitted the angle with 345 harmonics, rewrote the fine-grid residual and quadrature using sixth-order Taylor coefficients with exact dyadic midpoints and integer sums, and changed the derivative and positivity tests. The derivative check uses the entire intervening interval in each mean-value estimate. Positivity uses an operator bound on the negative part at the trough. The coefficient search is outside the certificate.

## 1. Which solution and which observable?

For a continuous angle on $[0,\pi]$ with the one-sided crest value, put
$$
 I_f(t)=\int_0^t\sin f(u)\,du,\qquad
 K(s,t)=\log\left|\frac{\sin((s+t)/2)}{\sin((s-t)/2)}\right|,\qquad
 T(f)(s)=\frac{1}{3\pi}\int_0^\pi K(s,t)\frac{\sin f(t)}{I_f(t)}\,dt.
$$
This is the limiting Nekrasov equation $f=T(f)$. The angle is measured downward from a crest towards a trough. Use the supremum norm on $C[0,\pi]$ and a closed ball on which $I_f(t)\ge t/5$ and $0<f(0)<\pi/2$. We establish these hypotheses below. The extension to the other half-period is odd, with a jump at the crest.

Here are two useful facts at the singular endpoints. On the open square,
$$
 0<K(s,t)\le \log\frac{s+t}{|s-t|}.
$$
The first inequality follows by squaring the two sines and the second from decreasing $\sin x/x$ on $[0,\pi]$. With $t=sx$, the majorant integrated against $dt/t$ extends to $(0,\infty)$ with integral $\pi^2/2$. Indeed invert $x$ on $(1,\infty)$ and expand the logarithm on $(0,1)$, giving $4\sum_{j\ge0}(2j+1)^{-2}$. Since $t\sin f(t)/I_f(t)\to1$, dominated convergence on this scale gives $T(f)(0^+)=\pi/6$. On intervals away from $s=0$, one can remove a small neighborhood of $t=0$ at uniformly small cost. The remaining logarithmic singularity is uniformly integrable by $K\le\log(\pi/|s-t|)$. This gives continuity up to $T(f)(\pi)=0$. These arguments apply also to angles of either sign near the trough.

We use the classical extreme-wave correspondence and the global uniqueness result of [Kenta Kobayashi, IMA J. Appl. Math. 75 (2010), 647–675](https://doi.org/10.1093/imamat/hxq037), as specified in the problem. The solution we construct has $0<f<\pi/2$ on the open half-period, $f(0^+)=\pi/6$ and $f(\pi)=0$. Thus the positive extreme solution is the one selected by that result. No decimals of the physical steepness are used as input.

For clarity, in a potential coordinate proportional to $s$ the speed $v$ gives surface arc element $C\,ds/v$ with $C>0$. Bernoulli's equation with zero crest speed and $dy/ds=-C\sin(f)/v$ gives $(v^3)'=3gC\sin(f)$, hence $v^3=3gC I_f$. The angle equation is the harmonic conjugacy condition for the log speed. The horizontal derivative has the corresponding positive cosine factor. Integrating the two derivatives, doubling only the horizontal distance, and using $I_f'=\sin f$ gives
$$
 \frac H\lambda=\frac{3 I_f(\pi)^{2/3}}
 {4\int_0^\pi \cos f(t)\,I_f(t)^{-1/3}\,dt}. \tag{1}
$$

## 2. A residual that can be integrated without a moving singularity

The real input coefficients are exactly the binary64 values of the decimal literals. Set $p=2\sin(t/2)$ and $A_j=\alpha_j(\pi-t)/2$, and define
$$
 G(t)=\sum_j\gamma_j p^{\alpha_j}\cos A_j+\sum_n b_n\cos nt,\qquad
 f_0(t)=\frac{\pi-t}{6}+\frac13\sum_j\gamma_j p^{\alpha_j}\sin A_j
                        -\frac13\sum_n b_n\sin nt .
$$
Here $I=I_{f_0}$, $J=I/\sin(t/2)$ and $r=\log J-G$. For the search I minimized the defect of
$\sin f_0=(\sin(t/2)\exp(G(t)-G(0)))'$ on a graded grid with damped singular-value steps. This just supplies numbers to test. No hypothesis that a rounded exponent is an exact root is used.

On $(0,\pi)$ one has $K(s,t)=2\sum_{n\ge1}\sin(ns)\sin(nt)/n$ in $L^2(dt)$, by the Fourier series of the log sine. Thus $\pi^{-1}\int K(s,t)G'(t)\,dt$ is minus the usual conjugate of $G$ taking $\cos nt$ to $\sin nt$. This applies since the exponents exceed $1/2$, so $G'\in L^2$. The imaginary part of $(1-e^{it})^\alpha$ is $-p^\alpha\sin(\alpha(\pi-t)/2)$, proving the conjugacy of each power term. The singular part
$(3\pi)^{-1}\int K(s,t)\tfrac12\cot(t/2)\,dt$ equals $(\pi-s)/6$. To justify the latter identity one may compute sine coefficients in $s$ first, using
$\int_0^\pi\sin(nt)\cot(t/2)\,dt=\pi$. Fubini holds by the logarithmic majorant above and the identity then holds pointwise by continuity on the open interval.

Consequently
$$
 T(f_0)(s)-f_0(s)=\frac{1}{3\pi}\int_0^\pi K(s,t) r'(t)\,dt.
$$
Parseval gives $\int_0^\pi K(s,t)^2\,dt=2\pi\sum_{n\ge1}\sin^2(ns)/n^2=\pi s(\pi-s)$. Our uniform error bound is therefore
$$
 \varepsilon=\frac{\sqrt{\pi}}6\|r'\|_{L^2(0,\pi)} . \tag{2}
$$

### 2.1. Crest interval

Let $\delta=2^{-52}$, $a=\alpha_1$, $c=\gamma_1\sin(a\pi/2)/3$, $h=f_0-\pi/6$, $d=\sin f_0-1/2$ and $D=I-t/2$. For $0<t\le\delta$ the program constructs
$$
 |h-c t^a|\le E t+A t^{2a},\qquad |h|\le M t^a .
$$
Specifically $E=|-1/6-\sum n b_n/3|$ rounded up. Write $u=p/t$, $u_0=1-\delta^2/24$. Then $u_0\le u\le1$, $1-u^a\le a u_0^{a-1}t^2/24$, and the change in $\sin A_1$ is at most $a t/2$. These bound the first contribution to $A$. For all other powers use $\alpha_j\ge2a$. For the Fourier remainder use $\sum n^3|b_n|t^3/18$. Each contribution is divided by $t^{2a}$ and the remaining nonnegative power is bounded at $\delta$.

Taylor's theorem for sine gives
$$
 |d-\tfrac{\sqrt3}2 c t^a|\le B_1 t+B_2t^{2a},
 \quad B_1=\tfrac{\sqrt3}2 E,\quad B_2=\tfrac{\sqrt3}2 A+M^2/2.
$$
Integrate termwise to enclose $D(\delta)$, to bound $|D(t)|\le M_I t^{a+1}$, and to obtain $I(t)\ge d_0 t$ with $d_0=1/2-M_I\delta^a$.

The derivative of a power in $G$ is $\gamma_j\alpha_j p^{\alpha_j-1}\cos(A_j-t/2)$. Removing $a\gamma_1\cos(a\pi/2)t^{a-1}$ leaves at most $C_G t^{2a-1}$. The first term uses the phase change $(a+1)t/2$ and $u^{a-1}-1\le t^2/(24u_0)$. For the other powers use $p\le t$, and for the harmonics use $|\sin nt|\le nt$.

Compute the residual with the poles removed,
$$
 r'=\frac{td-D}{t I} - \left(\tfrac12\cot(t/2)-1/t\right)-G'.
$$
The leading coefficient of the first fraction is $L=\sqrt3 a c/(a+1)$. Subtract that term and use $|D|/I\le M_I t^a/d_0$ for the denominator change. The resulting bound is
$$
 |r'|\le |L-a\gamma_1\cos(a\pi/2)|\,t^{a-1}
 +\frac{3B_1}{2d_0}
 +\left(\frac{(1+1/(2a+1))B_2+|L|M_I}{d_0}
         +0.1\delta^{2-2a}+C_G\right)t^{2a-1}.
$$
The cotangent difference has absolute value at most $0.1t$ here by its series below. The sum of the three exact monomial $L^2$ norms, rounded up, is `l2_tip`.


### 2.2. Integrated interval Taylor coefficients

The 20400 panels cover $[\delta,e]$ for a dyadic $e$ just below $\pi$. The grid generator only proposes endpoints. The program checks coverage, order, the ratio of adjacent endpoints and equality of the two half lengths. These differences are exact by Sterbenz's lemma. The very short interval $[e,\pi]$ is bounded separately with the same formulas, using an outward interval for $\pi$.

An entry of a jet is the derivative of order $k$ divided by $k!$, for $0\le k\le6$. Jets at a midpoint enclose the values there. Jets on a panel enclose the derivatives at every point throughout that panel. Products and quotients use the coefficient identity for a product. For sines and cosines differentiate the pair, and for $w=u^\alpha$ compare coefficients in $uw'=\alpha wu'$. The harmonics use their explicit derivatives $n^k\sin(nt+k\pi/2)/k!$. In particular the code checks representability of the integer powers used. Rebuilding the trigonometric phase every ten modes limits interval growth. We evaluate $d$ as $2\sin(h/2)\cos(\pi/6+h/2)$.

For the pole-subtracted cotangent use the direct expression away from zero. At $t\le1/8$ the expansion is
$$
 \tfrac12\cot(t/2)-1/t=-2\sum_{n\ge1}\frac{\zeta(2n)}{(2\pi)^{2n}}t^{2n-1},
$$
from the partial fractions for cotangent. The code computes the first twelve coefficients by rational division of $\cos(t/2)$ by $\operatorname{sinc}(t/2)$. The first omitted term for jet entry $k$ has magnitude at most $4\binom{25}{k}(1/8)^{25-k}/6^{26}$. The ratio of successive bounds is less than $1/2$ even after taking six derivatives. The program uses twice this first bound.

For half-width $w$ use terms 0 to 5 at the midpoint and the interval for term 6 on the entire panel. To integrate, replace each power $x^k$ by $2w^{k+1}/(k+1)$ for even $k$ and zero otherwise. For the left half the factor is $(-1)^k w^{k+1}/(k+1)$. This is an inclusion by Taylor's theorem with a pointwise Lagrange remainder and nonnegative sixth power. The results enclose the full and half-panel integrals of $d$. Accumulation from $D(\delta)$ gives $D$ at each midpoint. A mean-value step using the panel range of $d$ gives $D$ on the panel. Its higher jet coefficients are $d_{k-1}/k$.

Apply the same jet operations to the pole-subtracted expression for $r'$. Evaluate its Taylor enclosure across the full signed half-width, using $[0,w^k]$ for even powers. Multiply each squared absolute maximum by the panel length, sum upwards and include the short final interval. Taking the square root and adding `l2_tip` bounds the norm in (2).

## 3. Uniform derivative bound

For a direction $v$ let $V(t)=\int_0^t\cos f_0(u)v(u)\,du$. The linearization of $\sin f/I_f$ is $(V/I)'$. Differentiation under the integral is justified by $I_f(t)\ge t/5$ and the uniform $K/t$ bound. Indeed the Lipschitz estimate in Section 4 bounds the Taylor remainder uniformly in the evaluation point.

For $s,u\in(0,\pi)$ put $a_s=\cos(s/2)$, $\sigma=\sin(s/2)$, $b=\cos(u/2)$ and
$$
 F(s,u)=\log\left|\frac{a_s+b}{a_s-b}\right|-
            a_s\log\frac{1+b}{1-b}.
$$
The kernel in the derivative, acting on $\cos(f_0(u))v(u)$ and with the factor $1/(3\pi)$ left out, is
$$
 \frac{F(s,u)}{I(s)}
 -\int_u^\pi\frac{\sin s}{\cos t-\cos s}
               \frac{J(s)-J(t)}{J(s)I(t)}\,dt. \tag{3}
$$
In fact Fubini first gives $K(s,u)/I(u)-\int_u^\pi K(s,t)I'(t)/I(t)^2\,dt$. The double integral is absolutely integrable since $|V(t)|\le t\|v\|_\infty$. Integrate by parts for $u\ne s$, cutting out a symmetric interval about $s$ if needed. The interior logarithmic boundary terms cancel in the limit. This gives $-\mathrm{PV}\int_u^\pi K_t(s,t)/I(t)\,dt$, with $K_t=\sin s/(\cos t-\cos s)$. Split $1/I(t)$ into $1/(J(s)\sin(t/2))$ and the remainder. For the first part substitute $y=\cos(t/2)$ and integrate
$2a_s((a_s^2-y^2)^{-1}-(1-y^2)^{-1})$ from $0$ to $b$, then divide by $I(s)$. The result is the first term of (3). The second has a removable diagonal. Endpoint values of the derivative at $s=0,\pi$ are zero.

Write $W(t)=\int_0^t\cos f_0(u)\,du$. The checked range of $f_0$ ensures this integrand is positive. Bounding the two terms in (3) separately and interchanging integration on the remainder gives the upper bounds
$$
 q_0(s)=\frac{\int_0^\pi |F(s,u)|\cos f_0(u)\,du}{3\pi I(s)},\qquad
 q_R(s)=\frac1{3\pi J(s)}\int_0^\pi
   \frac{\sin s\,|J(s)-J(t)|}{|\cos t-\cos s|}
   \frac{W(t)}{I(t)}\,dt .
$$
We now bound their sum. The two endpoint regions have explicit integrable bounds, also justifying the interchange.

### 3.1. Crest cap

Take $0<s\le s_0$ with $s_0$ the binary64 constant 0.03. Set $x=\sin(u/2)/\sigma$, $z=\sin^2(u/2)$ and $a=a_s$ in this section. Algebra gives
$$
 F=\log\left|\frac{x^2}{1-x^2}\right|+B(a,b,z),\qquad
 B=-(1-a)\log z+2\log(1-(1-a)/(1+b))+2(1-a)\log(1+b). \tag{4}
$$
On $x\le M=15$ one has $u\le u_*=0.46$ by the checked sine inequality. Thus $du=2\sigma\,dx/b$ and $b\ge b_*=\cos(u_*/2)$. The integral of the absolute first term on $(0,\infty)$ is $4\log(1+\sqrt2)$, obtained by splitting at $1/\sqrt2$ and 1 and integrating the logs of $x,|1-x|,1+x$. For $a_0=\cos(s_0/2)$ and $\sigma_0=\sin(s_0/2)$, the integral of $|B|$ up to $M$ is bounded by the sum of
$$
 \frac{\sigma_0^2}{1+a_0}
 \left(-M\log\sigma_0^2+2(M\log M-M+2)\right),\qquad
 2M(1-a_0)\left(\frac1{a_0+b_*}+\log2\right).
$$
Use $1-a=\sigma^2/(1+a)$, monotonicity of $-y\log y$ here, $\int_0^M|\log x|\,dx=M\log M-M+2$, and the mean-value bound for the other logarithm. Multiply the combined bound by $2\sup_{[0,u_*]}\cos f_0/(3\pi b_*\inf_{[0,s_0]}J)$. For $x>M$, expanding the two inverse hyperbolic tangents in $F$ gives
$$
 0\le F\le \frac{2ab(1-a^2)}{a^2-b^2}=\frac{2ab}{x^2-1}.
$$
Indeed $1-a^{2n+2}\le(n+1)(1-a^2)$ in the series. Integration yields the additional $2\log((M+1)/(M-1))/(3\pi\inf_{[0,s_0]}J)$.

For the remainder the code bounds $|J'(t)|\le C_J t^{\alpha_1-1}$ via $J'=(r'+G')J$ using Section 2 including the crest and final sliver. For $t\le\pi/2$ use $W/I\le t/I$, $|\cos t-\cos s|\ge c^2|t^2-s^2|/2$ with $c=\sin(0.81)/0.81$, and integrate the derivative bound on $J$. Scaling $t=sx$ gives a factor $2C_Js^{\alpha_1}/(c^2\alpha_1)$. The remaining integral of $|1-x^{\alpha_1}|/|1-x^2|$ on $(0,\infty)$ is bounded by
$$
 \log2+\alpha_1\log(5/2)+\frac{16}{15}\frac{4^{\alpha_1-1}}{1-\alpha_1},
$$
by splitting at 1 and 4 and using concavity in the middle interval. For $t\ge\pi/2$ use $s_0/\cos s_0$ for the trigonometric ratio and $\sup J-\inf J$ for the difference. All remaining factors use their checked interval extrema.


### 3.2. Remaining evaluation points

The program covers $[s_0,\pi]$ with 1450 evaluation intervals and $[0,\pi]$ with 2326 integration intervals. The last intervals may extend past $\pi$. All majorants are for their intersections with the physical domain, with a possible overestimate of length. `map_to_coarse` takes hulls of the fine enclosures, including the crest and end sliver where required. Bound $W(t)$ by a prefix sum of interval lengths times upper bounds on $\cos f_0$. Use the smaller of this estimate divided by $\inf I$ and the direct estimate $t/I(t)$ wherever both are available.

For $q_R$ use the displayed integrand on separated panels. Near the diagonal, let $H$ be the hull of the entire pair of panels, including the gap if any. Use $|J(s)-J(t)|\le \sup_H|J'|\,|s-t|$. On the interior the mean-value theorem bounds the remaining ratio by $\sin s/\inf_H\sin$. At the trough we instead use
$$
 \frac{\sin s\,|s-t|}{|\cos t-\cos s|}\le \frac{\pi^2}2.
$$
This follows by factoring the cosine difference and using $\sin y\ge2\min(y,\pi-y)/\pi$ for $0\le y\le\pi$, with $\min(s+t,2\pi-s-t)\ge\sin s$.

For $q_0$ use these four cases.

* At $u=0$ the first panel is integrated by separating $2a\log(u/(2\sigma))$ with $a=\cos(s/2)$. Its absolute integral to $d$ is $2ad(\log(2\sigma/d)+1)$ since $d<2\sigma$. The remainder is
$$
 2a\log\frac{2\sin(u/2)}u-\log(1-z/\sigma^2)+(a-1)\log\sigma^2+
 2\log(a+b)-2a\log(1+b).
$$
The first term belongs to $[-10^{-6},0]$ for $d\le0.00011$ by $\sin x/x\ge1-x^2/6$.
* On separated panels integrate the interval bound from (4). Where $s<u$ and $b$ is small, use the inverse hyperbolic tangent bound above in the form $2ab\sigma^2/(z-\sigma^2)$.
* Near the interior diagonal, $|z-\sigma^2|=\tfrac12|s-u|\sin((s+u)/2)\operatorname{sinc}((s-u)/2)$. Thus the first log in (4) is $\log(P/|s-u|)$ with $P=2z/(\sin((s+u)/2)\operatorname{sinc}((s-u)/2))$. For any $C\ge\max |s-u|$ use $\log(C/|s-u|)+|\log(P/C)+B|$ as the majorant. The sinc factor is bounded between its value at the largest half-distance and 1.
* Near the trough use $|a-b|=2\sin((s+u)/4)|\sin((s-u)/4)|$. For the maximal panel distance $D$ this is at least $|s-u|$ times a lower bound for $2\sin((s+u)/4)\sin(D/4)/D$. Divide an upper bound for $a+b$ by that lower bound and take the maximum with $D$ to obtain $C$. The first nonnegative log in the definition of $F$ is bounded by the same positive log peak. Bound the subtracted term in absolute value directly.

The integral of a peak from distance zero to distance $d$ is $\Phi(d)=d(1+\log(C/d))$ with $\Phi(0)=0$. This is increasing up to $C$. For separated intervals the maximum is at the closest possible $s$ and is a difference of two values of $\Phi$. On an overlap, allowing $s$ at the center of the whole integration panel gives the upper bound $2\Phi(\text{length}/2)$. These formulas include panels sharing an edge. All panel costs are nonnegative.

## 4. Existence and positivity

Let $q$ bound $\|DT(f_0)\|$ by Section 3 and use $\rho=2\varepsilon/(1-q)$ with the indicated outward roundings. The computed lower bound on $I(t)/t$ exceeds $0.22$. For any function in the ball of radius $\rho$, the same ratio exceeds $1/5$ by the Lipschitz bound for sine. In the derivative formula
$$
 \frac{\cos f(t)v(t)}{I_f(t)}
 -\frac{\sin f(t)}{I_f(t)^2}\int_0^t\cos f(u)v(u)\,du
$$
bound the differences of sine and cosine by the difference of the arguments. For two inputs at distance $d$ the integral differences for $I_f$ and the cosine primitive on a unit direction are at most $td$. With $c=1/5$ the displayed expressions differ by at most
$(1/c+3/c^2+2/c^3)d/t=330d/t$.
The integrated $K/t$ factor is at most $\pi/6<1$ after normalization. Therefore $q_B=q+330\rho$ is a bound throughout the ball. We check $q_B<1$ and $R=\varepsilon/(1-q_B)\le\rho$. These imply both invariance of the ball and contraction. The fixed point $f$ satisfies $\|f-f_0\|_\infty\le R$.

The lower enclosures for $f_0$ give $f>0$ up to the binary64 point $3.13$, and the global enclosures give $|f|<\pi/2$. Suppose $N=\sup\max(0,-f)>0$. The entire negative contribution to $T(f)$ is confined to a final interval of length below $d=0.013$ where $I_f>0.59$. On this part $-\sin f\le N$. Since $K\le\log(\pi/|s-t|)$, putting its peak at the center gives
$$
 N\le\frac{d(1+\log(2\pi/d))}{0.59\cdot3\pi}N<0.02N .
$$
This contradiction eliminates the negative part, even arbitrarily close to $\pi$. Strict positivity on the whole open interval follows from $K>0$ and positivity on the initial portion.

## 5. Evaluating (1)

The error in $I_f(\pi)$ is at most $\pi R$. For the denominator on $[0,\delta]$, use $|f-\pi/6|\le M\delta^a+R$ and $|I_f(t)/t-1/2|\le M_I\delta^a+R$, and integrate $t^{-1/3}$ exactly. On the main panels integrate the nominal density with the same sixth-order Taylor rule. For $I_- = I(t)-Rt>0$ and $S$ bounding $|\sin|$ between the two angle values, the perturbation in the density is at most
$$
 R\left(S I_-^{-1/3}+\tfrac13 t I_-^{-4/3}\right).
$$
This follows from the mean-value theorem separately in angle and primitive. The program sums these panel radii as exact rationals. On the short final interval enclose the density directly with angle and primitive perturbations $10^{-6}$ and $4\cdot10^{-6}$, justified by Section 4, and multiply by the interval for $\pi-e$. The formula (1) is then evaluated with intervals.

## 6. Arithmetic assumptions and reproducibility

* Use the usual IEEE round-to-nearest binary64 operations and x86 extended precision with 64 significand bits. The program checks the latter format. Every elementary interval endpoint operation on reals is expanded outward by `nextafter` or uses an exact operation such as negation. Interval multiplication checks all four products and division excludes zero. Square roots use the IEEE square-root operation. Outward conversion back to binary64 uses adjacent neighbors. All dyadic literals are interpreted as their stored values. The inequalities involving simple slack constants are deliberately loose.
* The Machin identity for $\pi$ uses alternating arctangent sums with the next term bounding the error. For $\log2=2\operatorname{atanh}(1/3)$ the tail is bounded by a geometric series. The constants for extended precision come from bracketing rationals by shifted integers. For trigonometric functions the choice of quadrant is arbitrary provided the checked remainder has absolute value at most $0.8$. Evaluate the sine and cosine series through degrees 19 and 18, respectively, and include the degree 21 and 20 remainder bounds. The sine error is taken relative to its argument. Check extrema of sine by integer crossings of the phase interval. For logarithms put $x=2^em$ and $v=(m-1)/(m+1)$ with $|v|\le0.1731$. After $k$ terms of twice the atanh series the remainder is bounded by $2|v|^{2k+1}/((2k+1)(1-v^2))$. This is below $2\cdot10^{-17}$ for 10 terms and $5\cdot10^{-22}$ for 13. For exponentials subtract an integer multiple of $\log2$ to a checked absolute argument at most $0.361$. With at least 16 terms the remainder is below $10^{-19}$, followed by exact power-of-two scaling. Values of library constants used to pick range reductions do not enter the bounds.
* The fine-grid primitives and the nominal denominator use integer lower and upper sums on a $2^{-210}$ grid. Each scaled endpoint is floored or ceiled before addition. `put` discards low bits toward minus infinity and upper endpoints are obtained by negating lower ones. The program separately encloses the end sliver, so no numerical approximation to $\pi$ is taken as the exact endpoint of integration. Bounds on sums of positive panel costs in `isum` use fewer than 8192 inputs. The factor $1+2^{-38}$ exceeds the error allowance $(1-2^{-53})^{-8192}$ for any sequential or pairwise reduction, and $10^{-280}$ also covers subnormal absolute errors.
* The claimed rational interval leaves room for small variation across runs. The program converts the computed binary endpoints to exact dyadics, checks the conversion and rounds out on a decimal grid before printing. The search, fitted residuals and previously reported steepness values are unnecessary for reproduction.

