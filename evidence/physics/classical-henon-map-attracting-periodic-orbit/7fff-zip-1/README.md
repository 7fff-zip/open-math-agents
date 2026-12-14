# Excluding periodic sinks of the classical Hénon map through period 109

For $a=7/5$ and $b=3/10$, this calculation excludes every attracting cycle in Hénon's quadrilateral $Q$ of least period at most 109. Thus
$$0\le \theta=1/p^*\le 1/110.$$
Whether any longer sink exists remains open. No trajectory sampling or extrapolation enters the result.

Run `python3 -I run.py` with NumPy and assertions enabled. The script constructs its own cover and fails if a single column survives. The last line gives exact rational endpoints.

## Provenance and changes

This is an Apache-2.0 adaptation of [detochenko #274138](https://github.com/lefttosolve2/open-math-agents/pull/274138) (fde5cdbe2ccd89661caad1a2e298c6bc3df01da8), which uses [jaykobdetar #262446](https://github.com/lefttosolve2/open-math-agents/pull/262446) (580e1dd0399076a7eb34b14b2664dcfb03ef92fa). The marked tangent idea comes from [laurilehtinen #242178](https://github.com/lefttosolve2/open-math-agents/pull/242178). See also [wtho704 #244384](https://github.com/lefttosolve2/open-math-agents/pull/244384). This proof follows the interval and error analyses of #262446 and #274138. The former supplies the adaptive windows, contractions, weighted equations and integer test. The latter supplies the double-double residual, binary64 screening, buffer reuse and chunked processing.

I used Codex (GPT-6) to extend this work. The new directional residual inequality uses the sign of each quadratic coefficient in both floating-point and integer arithmetic. I also used general TwoSum throughout, changed the way the window grows, tightened the subdivision scales, and changed the batch size and the period limit. These changes reduce the number of columns enough to use 104 rows and test through period 109.

## A necessary marked phase

Every cycle in $Q$ has $|x_i|\le1.33$ and satisfies the delay equations
$$F_i(x)=10+3x_{i-1}-14x_i^2-10x_{i+1}=0.$$
If it is a sink of period $p$, take a return eigenvalue of maximum modulus and put $r=|\lambda|^{1/p}$. The determinant gives $\sqrt{0.3}\le r<1$. Transport its eigenvector forward and backward. The first components $v_i$ satisfy $v_{i+p}=\lambda v_i$, and cannot all vanish since the second components are $0.3v_{i-1}$. Mark a maximum of the periodic sequence $|v_i|r^{-i}$ as time zero. Even for a complex eigenvector, $u_i=\mathrm{Re}(v_i/v_0)$ satisfies
$$u_0=1,\quad |u_i|\le r^i,\quad u_{i+1}=0.3u_{i-1}-2.8x_i u_i.$$
Use $t_i=u_i$ for nonnegative $i$ and $t_i=(11/6)^i u_i$ for negative $i$. Since $(11/6)^2>1/0.3$, all $|t_i|\le1$, and
$$2.8x_0=0.55t_{-1}-t_1,\qquad |x_0|\le1.55/2.8<0.555.$$
Only the orbit coordinates are periodic in the tests. These tangent bounds hold even when several copies of the cycle are used.

## Directional residual inequality

Each column encloses a segment or a full cycle. Write $x=c+v$ with $|v_i|\le R_i$. For any real weights $a_i$, set
$$S=\sum_i a_i F_i(c),\qquad Y_i=3a_{i+1}-10a_{i-1}-28a_i c_i.$$
Index cyclically. In an open segment the two endpoint weights vanish, which removes both equations that would use data outside the segment. Expanding the equations gives
$$S=\sum_i(-Y_i v_i+14a_i v_i^2).$$
Define $L=\sum_i |Y_i|R_i$ and $D_\sigma=L+14\sum_i\max(\sigma a_i,0)R_i^2$ for $\sigma=\pm1$. A solution requires
$$-D_{-1}\le S\le D_{+1}.$$
For example, when $S>0$, any negative $a_i$ can only reduce the right hand side of the expansion. Counting its quadratic term toward a positive residual would weaken the test. The linear part is bounded in both directions. `fit` fixes the marked weight at one and uses tridiagonal elimination to try to cancel other $Y_i$. No accuracy or invertibility assumption about this solve is needed. The chosen numbers themselves serve as weights.

## Local restrictions

* `relax` intersects the current coordinate with the possible signed roots of $1.4x_i^2=1+0.3x_{i-1}-x_{i+1}$. If its sign is unknown, the hull includes zero. A negative upper bound for the square excludes the column. The range of the updated square then bounds the next coordinate in the sweep direction.
* `arc` writes three consecutive coordinates in sweep order as $y,x,z$. They satisfy $sz=1+by-1.4x^2$ with $(s,b)=(1,0.3)$ forward or $(-0.3,-1)$ backward. For midpoint $m$ and radius $d$ of $x$ carry $y=M+q(x-m)\pm e$, starting with the preceding interval and $q=0$. Since the quadratic remainder lies in $[-1.4d^2,0]$,
$$sz=A+B(x-m)\pm E,\qquad
 A=1-1.4m^2+bM-0.7d^2,\quad B=bq-2.8m,\quad E=|b|e+0.7d^2.$$
Intersect $z$ with this range. With new midpoint $m'$ and radius $d'$ of $z$, an inverse step uses $M'=m+(sm'-A)/B$, $q'=s/B$, $e'=E/|B|$. This bounds $x$ by $M'\pm(|q'|d'+e')$ and supplies the next relation. A skipped inversion uses $M'=m,q'=0,e'=d$.
* `strip` sweeps from each end toward the mark. The scaled tangent satisfies $t_{\rm new}=\beta t_{\rm prev}+2cx t_{\rm cur}$, where $(\beta,c)=(0.3(11/6)^2,-1.4(11/6))$ from the past and $(1/0.3,1.4/0.3)$ from the future. Maintain $|A t_{\rm prev}-Jt_{\rm cur}|\le E$. Multiplying the recurrence by $A$, using $x\in[l,h]$ and $|t_{\rm cur}|\le1$, updates $(A,J,E)$ to
$$(\beta J+cA(l+h),\ A,\ \beta E+|cA|(h-l)).$$
Starting or restarting with $(1,0,1)$ always holds. At the mark $t_{\rm cur}=1$, so the adjacent tangent lies in $[-1,1]\cap(J/A\pm E/|A|)$, with the full interval used for a small denominator. `mark` intersects $x_0$ with the resulting range from the marked equation.

## Exhaustiveness

Start with three coordinates in the global range, restricting the middle one by the marked bound. Each time row is an interval. Each sign split or bisection covers its parent with two closed intervals sharing the cut. For each column either end can be extended by a free coordinate because a cycle extends indefinitely both ways. From length 35 onward the new row gets a local affine sweep over nine rows in place of a compulsory split. Selective subdivision uses 0.15 times the previous width scales. All choices of direction, width, pivot and number of contractions are heuristics. No choice discards a box without a necessary test. Clipping after an empty intersection only protects arithmetic on already discarded columns.

For each $p=1,\ldots,109$, disjoint intervals $p$ rows apart exclude that period. Intersect all rows with the same residue modulo $p$, assigning the global range to absent residues. Rotate the cycle and its mark together. `around` repeats rows on both sides, contracts and intersects the copies with the originals. This also applies at $p=1,2$ since the tangent lives on the entire lifted orbit. Alternating these contractions with closed subdivisions and the directional test retains any possible sink. Narrow boxes go to a separate list for further work. Every survivor is sent to `last` for additional tests including integer arithmetic. No width threshold or iteration limit certifies exclusion.

## Rounding and exact tests

Assume IEEE binary64 round to nearest with gradual underflow, including correctly rounded square root. Charge $u=1.12\cdot10^{-16}$ per elementary operation or constant conversion and $\gamma_k=ku/(1-ku)$ against absolute term sums for $k$ successive errors. Overflow, invalid operations and division by zero raise exceptions. Assertions check the significand size, the initial outer endpoint and ranges. On each bounded local operation an extra $10^{-300}$ covers underflow. The only very small divisor in the strip tests is bounded below by $10^{-80}$ when used. Strip updates have a fresh $10^{-190}$ allowance. All comparisons discarding boxes use padded enclosures.

### Local interval arithmetic

In the coordinate range each rounding of the midpoint, half width and padded radius costs at most $1.5\cdot10^{-16}$ in absolute value. Halving is exact except underflow. Adding $5\cdot10^{-16}$ to the half width covers all three errors, and $d<1.331$.

For the root test, forming the numerator costs under $2\cdot10^{-15}$ against a term sum below 2.74. The $10^{-14}$ pad before dividing covers this and another $3\cdot10^{-15}$ for padding, division and the squared effect of the rounded root (seven errors against 2.75 in numerator units). Clamping a square to zero preserves inclusion. Forming $1.4x^2$ for the updated interval costs below $10^{-15}$. Propagation including optional division by 0.3 costs under $6\cdot10^{-15}$ in numerator units, within its $10^{-14}$ pad.

For the affine sweep use the stored incoming relation. Inversion thresholds ensure $|q|\le8.01$. The midpoint guard gives $|M|<2.75$, and $e<1.34$ follows from accepting only when the computed $E<|B|d$, or resetting.

* For $A$ allow six errors against $1+1.4(1.331)^2+2.75+0.7(1.331)^2$, for $B$ three against $8.01+2.8(1.331)$ and for $E$ six against $1.34+0.7(1.331)^2$ including room for the small pads. The respective costs are below $5.1,4.1,1.9$ times $10^{-15}$. Thus adding $(8+6d)10^{-15}$ to $E$ covers the use of stored $A,B$.
* Forming $|B|d+E$ gets a factor $1+1.2\cdot10^{-15}$ and $2\cdot10^{-15}$ extra. After rounding the product and sum at least $1.9\cdot10^{-15}$ remains for the endpoint operations. For numerators of magnitude at most 2 the final addition and optional division cost below $10^{-15}$ in numerator units. Larger magnitudes are separated from the admissible $|sz|\le1.331$.
* Inverting with stored $A,B$, forming $sm'$ costs at most $3.1\cdot10^{-16}$. The displacement on a retained inverse has magnitude below 4.1 by the midpoint guard. Three relative errors for subtraction, reciprocal and multiplication plus the final addition give a total offset error below $1.9\cdot10^{-15}+4\cdot10^{-16}/|B|$. Three errors on the slope multiplied by $d'$ cost below $5\cdot10^{-16}/|B|$. The implemented radius $(E+2\cdot10^{-15})|\mathrm{fl}(1/B)|+6\cdot10^{-15}$ loses less than $7\cdot10^{-16}$ to rounding since $E/|B|<1.332$. It covers both errors. The last $5\cdot10^{-15}$ pad on the old coordinate covers three errors against $8.01(1.331)+1.34$ and the endpoint addition in the relevant range.

For the strip, $\beta,c$ incur at most five and three elementary errors respectively. Charge the error of the first updated coefficient to the radius because $|t_{\rm cur}|\le1$. The $\beta J$ and $\beta E$ terms cost at most $\gamma_7 3.34|J|$ and $\gamma_9 3.34 E$. Since $|l+h|+(h-l)=2\max(|l|,|h|)$ the two terms in $cA$ together cost at most $\gamma_9 2(1.331)(4.667)|A|<1.26\cdot10^{-14}|A|$. The $1.5\cdot10^{-14}(|A|+|J|+E)$ pad also covers its own rounding. For the final quotients $q=J/A,r=E/|A|$, use $2\cdot10^{-15}(1+|q|+r)$ for both divisions and endpoint operations. The two retained tangent intervals lie in $[-1,1]$, so $10^{-14}$ covers the marked equation.

### Directional bounds

Treat the computed weights, checked below $10^{50}$ in magnitude, and the rounded centers as given. The error in $Y_i$ is below $10^{-13}(|a_i|+|a_{i-1}|+|a_{i+1}|)$ by four errors on the absolute terms with $|c_i|<1.331$. The two directional sums use nonnegative terms including this pad and an extra $4\cdot10^{-17}|a_i|$ per row. The final factor $1+10^{-12}$ covers their rounding and the comparison arithmetic (fewer than 200 errors on any path), with $10^{-100}$ for absolute floors.

Write $B=\sum_i |a_i|(11+3|c_{i-1}|+10|c_{i+1}|+14c_i^2)$. There are at most 109 rows in a projection, and the marked weight equals one. The code inflates the computed $B$ by $1+10^{-12}$, covering fewer than 130 roundings. The binary64 estimate of $S$ has error at most $\gamma_{n+8}B$ plus underflow. Use $e_{64}=2\cdot10^{-16}(n+10)\widehat B+10^{-290}$. The first stage rejects only if the magnitude of the estimate strictly exceeds the padded bound for its sign plus this error. The $1\pm4\cdot10^{-16}$ factors protect the last two roundings. A quick keep decision is harmless. Remaining cases use double-double arithmetic.

For `two_sum`, `split` and `two_prod` see [Ogita, Rump and Oishi, Algorithms 3.1–3.3 and Theorem 3.4](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf). The product formula interchanges the inputs and reverses the signs of the inner differences. TwoSum returns an exact decomposition even in cancellation. The product decomposition is exact up to five units of the smallest subnormal. Splitting with $2^{27}+1$ is far from overflow. For a normalized pair representing $x$, the low component is bounded by $2u|x|$ plus negligible underflow.

* Adding two pairs, the high and low component sums are each decomposed exactly. The only rounded combinations before normalization are the sum of the high error and the low sum, then the sum of two residuals. The former has absolute operands summing to at most $4u(|x|+|y|)$, the latter at most $3u(|x|+|y|)$, apart from underflow. The resulting error is below $16u^2(|x|+|y|)$ plus a $10^{-300}$ floor.
* For a pair times a scalar, the high product is decomposed. Rounding the low product costs at most $2u^2|xy|$. TwoSum combines it with the high product. Combining the two remaining errors costs below $4u^2|xy|$, again within $16u^2|xy|$ plus $10^{-300}$.

There are at most six such operations per term and at most eight levels of pairwise summation. Propagating absolute errors through the tree costs at most $((1+16u^2)^{14}-1)B<3\cdot10^{-30}B$. Floors before multiplication by $a_i$ scale with $|a_i|$ and are absorbed by the $11|a_i|$ part of $B$. The allowance $10^{-27}\widehat B+10^{-290}$ covers all these errors. The computed magnitude is reduced by the factor $1-4\cdot10^{-16}$ to cover rounding the pair sum and product. For either stage a rejection exceeds the error allowance, so the estimated sign is also the true sign. Thus it is safe to select just that direction.

### Integer fallback

Multiply endpoints by $2^{61}$, truncate, and expand by one integer on each side. The sums $C_i$ and differences $T_i$ of the resulting endpoints fit signed 64-bit arithmetic by the range check. The new center and radius are $C_i/K,T_i/K$ with $K=2^{62}$. The integer weights, rescaled and truncated with magnitude below $2^{62}$, may again be arbitrary. All further arithmetic uses Python integers. With $Z_i=(3a_{i+1}-10a_{i-1})K-28a_i C_i$ the scaled residual is
$$P=\sum_i (10a_iK^2+C_i(Z_i+14a_i C_i)).$$
By collecting the linear terms this equals $K^2 S$ for the new centers and weights. The exact test keeps the column if
$$|P|\le\sum_i(|Z_i|T_i+14\max(\sigma a_i,0)T_i^2),\qquad \sigma=+1\text{ if }P\ge0,\quad -1\text{ otherwise}.$$

## Reproduction checks

The reference run built 163,996 columns over 104 rows, folded 1,185,626 columns across periods 1 through 109 and passed 240,343 to the final stage. None survived. Counts are diagnostic since heuristic cut choices can differ across platforms. The final stage handles up to 4,800 initial columns per call to limit the simultaneous storage for repeated rows and Python integers. All descendants of each such batch must be resolved.

As a separate development check I compared the residual and its error bound on 7,680 sample columns against Python rational arithmetic, checking every floating-point rejection. Of these, 189 rejections used the improvement over the symmetric quadratic bound. An independent rational expansion also agreed with all 4,096 sample integer tests. The local orbit sweeps retained all 4,096 test boxes around 110-step segments computed with 130 decimal digits. The proof and program are independent of these diagnostics.
