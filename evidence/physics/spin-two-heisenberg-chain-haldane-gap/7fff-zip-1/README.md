# A second pair of seven-site witnesses for the periodic spin-2 chain

For the nearest-neighbor isotropic chain at $J=1$, the proposed interval is

$$
0\le \liminf_{L\to\infty,\ L\ {\rm even}}(E_1(L)-E_0(L))
\le \limsup_{L\to\infty,\ L\ {\rm even}}(E_1(L)-E_0(L))
\le 4833/20000 = 0.24165 .
$$

Ordering of the two distinct energies gives the lower bound. **The question of a positive lower bound remains outside this certificate.** The proof of the upper bound uses three staggered trials, reflection positivity, an independent energy bound and a local inequality on eight sites.

## What changed

I adapted the proof, code and numerical data of [sturdy4days, PR 289462](https://github.com/lefttosolve2/open-math-agents/pull/289462) under the project Apache 2.0 license. The input Git blobs for the program and explanation were respectively e0bd2a90e4fbbc64b38808df239a0a6462efc0bb and f4fbc05fb154852475d141d34621cbbf653cb1b6. The earlier upper endpoint was $0.242$. The sections below retain the original spectral, reflection, stationary-state and rounding arguments, including their earlier credits. I have omitted the separate thermal and conditional results.

The new step uses the low modes of the eight-site operator to choose a second family of seven-site columns. It optimizes a general symmetric translation witness and a general skew stationarity witness in those columns. Each contributes zero in ground expectation. The second pass constructs every sector anew and checks it with both families of witnesses. Section 3 describes the parameterization and Section 5 accounts for its rounding error.

## Reproduction and review

Run `python3 -I run.py` under the project Python and NumPy pins on x86-64 Linux. The program checks the stationary trial, the rational polynomial identities, all dimension and norm bounds and all 17 total-spin sectors of the $5^8=390625$ dimensional Hilbert space. Its last line gives the interval with rational endpoints. The only use of floating-point eigenspace estimates is to propose witnesses. The residual checks on the full matrices have a remaining margin of $0.0042-0.003-0.0001-0.001=0.0001$.

Start with (1a) and (RP), then use the energy bound in (2). The assumption of infinitely many even rings with gap at least the proposed upper endpoint gives a state in which the local operator has nonpositive expectation. Strict positivity of every block yields the contradiction.


## Earlier inputs

The starting point is [jaykobdetar's PR 265143](https://github.com/lefttosolve2/open-math-agents/pull/265143) at [4a9c2acf](https://github.com/lefttosolve2/open-math-agents/commit/4a9c2acf1b305f7e9089b0700d08083301f1ce6f). That work supplies the initial spatial factors, exchange weights, trial tensor and potential, the oriented stationarity terms, and the starting scalar filter with upper endpoint $0.2609$. The starting arrays come from Git blob `b8aa223fb28204bcf0fa75015a6b4a484fd9494a`. Desk note 2421417 also explains how to vary the energy multiplier. We retain most exchange and stationarity weights. The new trial for energy density is described in Section 4. We change the last spatial column, the energy multiplier, the nearest-neighbor weights and the spectral test. We check the necessary inequalities afresh. No verdict on that PR is assumed.

The Racah, path and polynomial routines build on [sturdy4days's archived calculation](https://github.com/sturdy4days/open-math-agents/commit/09bf98d073357ae02de10c83da943e4783ef0b3d) and desk note 2414310. Earlier approaches include [Lauri Lehtinen](https://github.com/lefttosolve2/open-math-agents/pull/241030) and [dguera](https://github.com/lefttosolve2/open-math-agents/pull/252828). The two-component filter, new low-rank witnesses (`COLUMNS` and `CURRENTS`), auxiliary-spin calculation of the full nested commutator, assembly and residual tests were developed for this contribution with Codex (`gpt-6.3-astra`). We used NumPy, SciPy and Clarabel for the search. The search is unnecessary for verification. The [first version](https://github.com/sturdy4days/open-math-agents/commit/e12a2385675d4fe39c38b5589495be42e5cd653f) gave 0.25275. The [next version](https://github.com/sturdy4days/open-math-agents/commit/9c7e21e6c9284757a030e78504a9f790ca656ae1) introduced the split commutator and gave 0.249. This revision adds the reversal-even three-site trial, its three-component polynomial test, the three-site reflection trial, more columns, the correlation estimates and independent calculations for the conditional lower bound.

## 1. Finite rings and the spectral inequality

Suppose infinitely many even rings have gap at least $b=4833/20000$. The Lieb–Mattis theorem for a connected bipartite antiferromagnet on equal sublattices gives a unique singlet ground state. Its expectations are invariant under translations, reflection and spin rotations. Pass to a subsequence along which all expectations on finite windows converge, by finite-dimensional compactness and diagonal extraction. Use $\omega$ for their limits and put

$$
 h_{ij}=\mathbf S_i\cdot\mathbf S_j,\quad
 g_r=(-1)^r\omega(h_{0r}),\qquad g_0=6,\quad t=g_1.
$$

The trial state below proves $t\ge T=4.76124821542906$.

### The first two staggered trials

Fix a window of $N$ consecutive sites and take the ring length to infinity first. Let $f_i$ be a scalar on the adjacent pair $i,i+1$ with eigenvalues `BOND_VALUES` divided by `BOND_SCALE` in order of pair spin $0,1,\ldots,4$. Here the eigenvalues are $(0, 0.008419, 0.090338, 0.350203, 0.908364)$. Define

$$
 A_N^\alpha=N^{-1/2}\sum_{i=0}^{N-1}(-1)^i S_i^\alpha,\qquad
 V_N=\sum_{i=0}^{N-2} f_i,\qquad B_N^\alpha=[V_N,A_N^\alpha].
$$

The second operator is a sum of terms supported on single bonds, with the same normalization and alternating sign. It is anti-Hermitian. Both triples transform as vectors under spin rotations, so their expectations in the singlet vanish and their actions on it are orthogonal to the ground state.

Fix $u=6.99$ and put $P(x)=ax+dx^3+ex^5$. Define

$$
 R(x)=(x^2-b^2)(x^2-u^2),\qquad
 M(x)=\begin{pmatrix}
 P(x)-1 & eR(x)\\
 eR(x) & e(x^3+\nu x)
 \end{pmatrix}.
$$

Here $\nu=387/500$ (`NU`) and $r=b/u$. Take

$$
 a=\frac{2-5r^3+3r^5}{2b(1-r^2)^2},\quad
 d=\frac{5/2-2au}{u^3},\quad
 e=\frac{au-3/2}{u^5}.
$$

The sign test can be checked by hand. Let $D_0=2bu^3(b+u)^2$, $t_0=b+2u$ and $\eta=t_0(\nu+b^2)-bu^2$. Clearing denominators gives

$$
\begin{aligned}
 D_0(P(x)-1)
 &=(x-b)(x-u)^2\left[t_0 x^2+t_0^2x+2u(b+u)^2\right],\\
 D_0^2\det M(x)&=(x-b)(x-u)^2 t_0 Q(x),\\
 Q(x)&=\eta x^2(x+t_0)
 +u\left[b^2(2b+u)t_0+2\nu(b+u)^2\right]x+b^3u^2t_0.
\end{aligned}
$$

Here $\eta>0$ by substitution, and $e=t_0/D_0>0$. Thus the diagonal entries and determinant are nonnegative for $x\ge b$. Independently, `filter_coefficients` checks $e>0$ and divides both $P(x)-1$ and $\det M(x)$ by $(x-b)(x-u)^2$ exactly, obtaining nonnegative coefficients. For every energy eigenvector with excitation energy $x>0$ take its two matrix elements from the ground state for $A_N^\alpha,B_N^\alpha$. The quadratic form of $M(x)$ on this pair is nonnegative on the rings under consideration. Sum over excited eigenvectors and components. This variational test controls the norm of the first trial vector using the energy moments of both.

Here are the operators representing those moments. Write $\operatorname{ad}_H X=[H,X]$ and

$$
 L_k(U,V)=\tfrac12\sum_\alpha [ (U^\alpha)^\dagger,\operatorname{ad}_H^k V^\alpha].
$$

For the combinations below, if $U^\dagger=\epsilon_U U$ and similarly for $V$, then $(-1)^k\epsilon_U\epsilon_V=-1$. Inserting energy eigenvectors, the first product in the commutator gives the mixed moment $\sum_{\alpha,m>0} (E_m-E_0)^k\overline{U^\alpha_{m0}}V^\alpha_{m0}$, counting eigenvectors with multiplicity. The second product gives its negative conjugate by the sign identity. Hence the expectation of $L_k$ is the real part of that moment. In particular the adjoint contributes a minus sign for $L_k(B,B)$.

On an open interval of length $l$ use its internal bonds for the Hamiltonian and for $V_l$. Omit the normalization from both vectors. Define the following three local operators, with all terms evaluated on the same interval.

$$
\begin{aligned}
 F_1(l)&=L_1(A,A),\\
 F_3(l)&=L_3(A,A)+\frac{e}{d}\left[-2(b^2+u^2)L_2(A,B)+2b^2u^2 L_0(A,B)+\nu L_1(B,B)\right],\\
 F_5(l)&=L_5(A,A)+2L_4(A,B)+L_3(B,B).
\end{aligned}
$$

Thus $aF_1+dF_3+eF_5$ accounts for all terms other than the subtracted norm. Set

$$
C_m=F_m(m+1)-\tfrac12(F_m(m)_{\rm left}+F_m(m)_{\rm right}).
$$

Take first the large-ring subsequence limit, then $N\to\infty$. Every nonzero commutator word touches a connected interval. A spin occupies one site, a term of $B$ two sites, and each successive commutator with one bond adds at most one site. The final commutator needs overlap too. Thus each word in $F_m$ uses $s\le m+1$ sites. Translation preserves the product of the two staggered signs. Each word with its relative positions fixed occurs $l-s+1$ times when $l\ge s-1$, so the difference counts it once in expectation. The full-ring calculation differs at only boundedly many translates per word at the two boundaries, divided by $N$. Direct spin commutation gives $C_1=-4h_{01}$.

Consequently the limiting squared norm $D$ for the first trial, summed over components, obeys

$$
D\le4at+d\omega(C_3)+e\omega(C_5). \tag{1}
$$

The convergence of this norm also follows from the next argument, using the finite upper bound on its limsup.

### A third trial on three consecutive sites

Use the edges $e_0=(0,1),e_1=(1,2),e_2=(0,2)$. On sites $i,i+1,i+2$ define the vector
$$
 \begin{aligned}
 L^{Z}_{i,k}&=\sum_{a=0}^2\sum_{d=0}^4
 \frac{{\tt EXTRA}_{kad}}{10^7} P_{i+e_a,d},\\
 Z_i^\alpha&=\tfrac12\sum_{k=0}^2\{S_{i+k}^\alpha,L^Z_{i,k}\},\qquad
 Z^{[N]}=N^{-1/2}\sum_{i=0}^{N-3}(-1)^i Z_i .
 \end{aligned}
$$

Here $\{U,V\}=UV+VU$, and $P_{i+e_a,d}$ projects the indicated pair onto total spin $d$. Each projector is a rotation scalar and is even under time reversal. The program checks that the coefficient array is invariant under reversing the three sites, which interchanges $e_0$ and $e_1$. Thus the Hermitian vector $Z_i$ is even under site reversal and odd under time reversal. Its singlet expectation vanishes. We will estimate the norm of $A_N+Z^{[N]}$. Put

$$
 d'=-\frac{1}{bu(b+u)},\qquad a'=\frac1b-d'b^2,\qquad
 h(x)=\begin{pmatrix}a'x+d'x^3-1\\ d'(x^2-b^2)\end{pmatrix}.
$$

Use the polynomial matrix on the three trials $A_N,B_N,Z^{[N]}$ given by
$$
 M_3(x)=\begin{pmatrix}M(x)&h(x)\\h(x)^t&x/b-1\end{pmatrix}.
$$

There is a direct sum of squares. For real amplitudes $s,t',w$ put $v=(s,t',w)^t$. With the preceding $D_0,\eta$, expansion gives
$$
\begin{aligned}
 D_0 x\,v^t M_3(x)v
 &= 2u x(x-b)
 \left[(x-u)(x+b+u)s+(x+b)t'-u(b+u)w\right]^2\\
 &\quad+b(x^2-b^2)(x-u)^2(xs+t')^2+(b^3u^2+\eta x^2)(t')^2 .
\end{aligned}
$$
All terms are nonnegative for $x\ge b$. Apply the same identity to real and imaginary parts of complex amplitudes separately. The identity holds even at the two roots. As a separate check `filter_coefficients` divides the determinant exactly by $(x-b)^2(x-u)^2$ and checks the coefficients of the quotient.

In an open window of length $l$ write $Z$ for the unnormalized alternating sum over the triples it contains. In addition to the old moments use

$$
 \mathcal T_l=2a'L_1(Z,A)+
 2d'\left[L_3(Z,A)+L_2(Z,B)-b^2L_0(Z,B)\right]+ b^{-1}L_1(Z,Z).
$$

All five terms have the required adjoint parity. Each nonzero connected word occupies at most six sites. Three internal commutations on a single spin or two on a bond can reach four sites. The final commutation with a three-site vector can add two sites. One internal commutation on a three-site vector followed by one more three-site vector obeys the same bound. The earlier counting therefore applies with $\mathcal T=\mathcal T_6-\tfrac12(\mathcal T_{5,\rm left}+\mathcal T_{5,\rm right})$. The constant terms in the polynomial matrix subtract precisely the squared norm of the sum. Calling its limit $D_*$, we obtain

$$
 D_*\le 4at+d\omega(C_3)+e\omega(C_5)+\omega(\mathcal T). \tag{1a}
$$

The same estimate first holds for a limsup. In particular the separate squared norms of $A_N$ and $Z^{[N]}$ stay bounded by (1) and the triangle inequality. The limits follow below.

## 2. Reflection and correlations

Reflect the ring across two opposite bonds and compose with spin time reversal on the other half. The antilinear map $\theta$ changes the sign of each reflected spin component. For one half Hamiltonian $H_+$ the full interaction is
$H_++\theta H_+-\sum_i X_i\theta X_i$ with $X_i$ the spin components at the cuts. At inverse temperature $\tau$ the product formula expresses $\exp(-\tau H)$ as a limit of positive linear combinations of $Y\theta Y$. Indeed expand each crossing exponential in its power series and use that products preserve this form. Each trace of $Y\theta Y$ is a squared modulus by factorization. The same holds after multiplication by $B\theta B$ for a half-chain observable $B$. Take zero temperature and the ring limit. Applying this to linear combinations of staggered spin components at depths $i,j\ge0$ from the cut gives the positive semidefinite matrix $(g_{i+j+1})$.

The Hamburger moment theorem yields $g_r=\int x^{r-1}\,d\rho$ for $r\ge1$ with positive mass $t$. All even moments are bounded by 6, so the support is in $[-1,1]$. The finite-window kernel $\sum_{r=1}^{N-1}(1-r/N)x^{r-1}$ increases on the nonnegative half as $N$ grows and is bounded in absolute value by one on the negative half by alternating summation. Its limit is $1/(1-x)$ with divergence at $1$. Apply the same argument to the uniform spin sum, whose kernel is the negative of this one at $-x$. Nonnegativity of its norm and (1) give

$$
D=6+2\int\frac{d\rho}{1-x}<\infty,\qquad
\int\frac{d\rho}{1+x}\le3.
$$

In particular both endpoint atoms are absent.

With $v=(1,x,\ldots,x^4)^t$ and $G$ the matrix `FACTOR`, the code forms $q(x)=4\|G^tv\|^2/\|G^t\mathbf1\|^2$. Exact polynomial division gives

$$
2(1+x)+\beta(1-x)-(1-x^2)\sum_{r=1}^7 c_rx^{r-1}=q(x)\ge0,\qquad\beta\ge0.
$$

Integrating after division by $1-x^2$ gives $6-3\beta+\sum c_rg_r\le D$.

### The reflection space

We will use all terms of the polynomial identity, including its sum of squares. For triples of local observables supported on the left half, with components Hermitian, take the real positive semidefinite form

$$
 (U,V)_\theta=\sum_\alpha\mathop{\rm Re}\omega(U^\alpha\theta V^\alpha).
$$

Use the same reflection limit as above. Write $s$ for the spin at depth zero. Let $X$ translate all sites of an observable one step deeper into the left half and multiply the result by $-1$. Translation invariance gives $(XU,V)_\theta=(U,XV)_\theta$. In particular $(s,X^i s)_\theta=g_{i+1}$. The sign in $X$ compensates for the staggered convention.

Write $\|U\|_\theta^2=(U,U)_\theta$. The sequence $a_i=\|X^i U\|_\theta^2$ is bounded above by the sum of squared operator norms of the original three components. It satisfies

$$
 a_i-2a_{i+1}+a_{i+2}=\|(I-X^2)X^i U\|_\theta^2\ge0.
$$

Its successive differences are nondecreasing, so none can be positive. Thus $X$ is a contraction in this form and preserves its null space. Put $B=I-X^2$, which is positive in this form.

### Correlations of the two Hermitian trials

Complete the real reflection space after quotienting by its null space. The bounded symmetric contraction $X$ is self-adjoint here. Use its spectral resolution $E(dx)$ and denote $(v,E(dx)w)_\theta$ by $d\rho_{vw}$. Thus $\rho_{ss}=\rho$ by the moments. Take the cut between sites 0 and 1, and let $\Gamma=Z_{-2}$. Time reversal and the reversal symmetry of the triple give $\theta\Gamma=-Z_1$. Consequently

$$
\begin{aligned}
 (s,X^{r-1}\Gamma)_\theta&=(-1)^r\omega(\mathbf S_0\cdot Z_r) \quad(r\ge1),\\
 (\Gamma,X^{r-3}\Gamma)_\theta&=(-1)^r\omega(Z_0\cdot Z_r) \quad(r\ge3).
\end{aligned}
$$

For possibly overlapping vectors use the Hermitian product $U\circ V=\tfrac12\sum_\alpha\{U^\alpha,V^\alpha\}$, equal to the dot product for disjoint supports. Define
$$
 U_0=4\mathbf S_0\circ Z_0-2\mathbf S_1\circ Z_0+Z_0\circ Z_0-2Z_0\circ Z_1+2Z_0\circ Z_2 .
$$
The norm of the sum satisfies
$$
 D_*=6+\omega(U_0)+2\int\frac{d\rho_{s+\Gamma,s+\Gamma}}{1-x}.
$$

Indeed the $Z$ sum has $N-2$ terms. The diagonal terms and those with supports overlapping by one or two sites give the last three terms of $U_0$ in the limit. In the spin–$Z$ sum the separation $r$ (start of the triple minus spin site) pairs with $-2-r$ by reflection. These have the same staggered sign. The terms at 0 and $-2$ give $4\mathbf S_0\circ Z_0$ together, while the self-paired term at $-1$ gives $-2\mathbf S_1\circ Z_0$. For disjoint terms at positive separation $r$ the weights per orientation are $(N-2-r)/N$ in the spin–$Z$ and $Z$–$Z$ sums. Their kernels are therefore $\sum_{j\ge0}(1-(j+c)/N)_+x^j$ for $c=3,5$ respectively. The spin–spin sum uses $c=1$.

These kernels have the same limit on $[-1,1)$, are bounded by one on $[-1,0]$ by alternating summation, and increase on $[0,1]$. The bounded norm of $Z^{[N]}$ and the formula for the diagonal measure give $\int(1-x)^{-1}d\rho_{\Gamma\Gamma}<\infty$. In particular $\Gamma$ has no spectral mass at 1. By Cauchy–Schwarz on spectral projections the cross measure has integrable total variation with this weight too. This proves the formula including convergence, with no assumption on a gap of $X$.

### Using the slack in the reflection estimate

Write $r=G^t\mathbf1$, $f(x)=2G^tv/\|r\|$ with the previous monomial vector $v$, and $j(x)=(1+x)f(1)/2$. Thus $\|f(x)\|^2=q(x)$. Put

$$
 Q_*(x)=\frac{2-f(x)^t f(1)/2}{1-x}=\sum_{k=1}^4 q_k x^{k-1}.
$$

This is a polynomial since $\|f(1)\|^2=4$. The rational division in `trial_polynomials` uses the successive partial sums of coefficients of the numerator. The following identity extends the earlier scalar division.
$$
 \frac2{1-x}\begin{pmatrix}1&1\\1&1\end{pmatrix}
  +\frac{\beta}{1+x}\begin{pmatrix}1&0\\0&0\end{pmatrix}
 =\begin{pmatrix}\sum c_kx^{k-1}&Q_*\\Q_*&1\end{pmatrix}
  + \frac{[f,j]^t[f,j]}{1-x^2}.
$$

Integrate entry by entry against the spectral measures of $s,\Gamma$ and sum. Let $R_*$ denote the contribution of the last matrix. It is the sum over coordinates $i$ of the integrals of $1/(1-x^2)$ against the diagonal measures of $f_i(X)s+j_i(X)\Gamma$. These integrals are finite by the endpoint bounds for $s,\Gamma$ and the factor $1+x$ in $j$. At $-1$ the only possible mass is in the $\Gamma,\Gamma$ entry, for which the last term has continuous value zero. The possible atom contributes through the constant 1. We get

$$
 6-3\beta+\sum c_kg_k+\omega(U_1)+R_*\le D_*,
\quad U_1=U_0-Z_0\cdot Z_3+
 2\sum_{k=1}^4 q_k(-1)^k\mathbf S_0\cdot Z_k .
$$

Now retain the last coordinate of the square. With indices starting at zero put
$$
 p(x)=\frac{2\sum_{i=0}^4G_{i,4}x^i}{\lceil\|r\|\rceil},
 \qquad c_*=\frac{2r_4}{\lceil\|r\|\rceil},\qquad
 v_*=p(X)s+\tfrac12 c_*(I+X)\Gamma .
$$
The ceiling only shrinks this coordinate. In particular, for every positive integer $m$,
$$
 \sum_{i=0}^{m-1}\|X^i v_*\|_\theta^2
 =\int\sum_{i=0}^{m-1}x^{2i}\,d\rho_{v_*v_*}\le R_* .
$$

For **any** local triple $Y$ in the left half we have
$$
 2(Y,v_*)_\theta-(Y,BY)_\theta\le R_* . \tag{RP}
$$

To see this without assuming a bounded inverse for $B$, set $z_m=\sum_{i=0}^{m-1}X^{2i}v_*$. The squared norms in the sum above are nonincreasing, so $m\|X^{2m}v_*\|_\theta^2\le R_*$. Since $Bz_m=v_*-X^{2m}v_*$, we have $(z_m,Bz_m)_\theta\le R_*$ by the same sum and $(X^{2i}v_*,X^{2m}v_*)_\theta=\|X^{i+m}v_*\|_\theta^2$. Now expand $(Y-z_m,B(Y-z_m))_\theta\ge0$ and use Cauchy–Schwarz on $(Y,X^{2m}v_*)_\theta$. Letting $m$ tend to infinity proves (RP).

### A three-site reflection trial

Use the following $Y$, writing $0,1,2$ for depths. Set $e_0=(0,1),e_1=(1,2),e_2=(0,2)$. Let $P_{e,d}$ project the two spins on edge $e$ onto total spin $d$. Use

$$
 L_i=\sum_{k=0}^2\sum_{d=0}^4\frac{{\tt DRESS}_{ikd}}{10^7}P_{e_k,d},\qquad
 Y^\alpha=\tfrac12\sum_{i=0}^2\{S_i^\alpha,L_i\}.
$$

Each $P_{e,d}$ is a real polynomial in $h_e$, since the five exchange eigenvalues $-6,-5,-3,0,4$ are distinct. Thus $L_i$ is a rotation scalar, even under time reversal, and the Hermitian vector $Y$ changes sign under time reversal. Write $Y_{abc}$ for its copy at physical sites $a,b,c$ in that order. If $p(x)=\sum p_i x^i$, put $g'_i=(-1)^{i+1}p_i$. The part involving the original spin and the two copies of $Y$ is

$$
\begin{aligned}
 J={}&Y_{210}\cdot\sum_{i=0}^4 g'_i\mathbf S_{3+i}
       +\sum_{i=0}^4g'_i\mathbf S_{4-i}\cdot Y_{567}\\
 &+\tfrac12\big(Y_{210}\cdot Y_{345}+Y_{432}\cdot Y_{567}\big)
      -Y_{210}\cdot Y_{567}.
\end{aligned}
$$

To check the signs, the reflected spin in $(Y,X^i s)_\theta$ is $(-1)^{i+1}\mathbf S_{3+i}$ at a cut between 2 and 3. The second linear term is its mirror. The negative of $(Y,Y)_\theta$ pairs the triples immediately across the cut, with **positive** sign, averaged over two translates. The term $(Y,X^2Y)_\theta$ leaves two empty sites and has negative sign.

For the part involving $Z$ we have $(Y,\Gamma)_\theta=-\omega(Y_{210}\cdot Z_3)$ and $(Y,X\Gamma)_\theta=\omega(Y_{210}\cdot Z_4)$. Define
$$
 U_2=U_1+c_*Y_{210}\cdot(Z_4-Z_3).
$$
Then (RP) gives the full lower bound
$$
 6-3\beta+\sum c_kg_k+\omega(J)+\omega(U_2)\le D_* .
$$

### Computation of the reflection trial

For $3\le a\le7$ write $M_a=Y_{210}\cdot\mathbf S_a$. In `dressed_pair` compute $M_3$ from the exchanges with site 3, multiplying by the three $L_i$ and taking the symmetric part. To extend $M_a$, add an identity on the next site and exchange it with the spectator at $a$. The function `right_factor` takes a matrix $U$ and adds the prescribed multiple of $(L_i U+U L_i)/2$ to the accumulator, with $L_i$ on the last three sites. For an adjacent pair, `spinweight` uses the Racah change of basis below, replacing the diagonal exchange values by the five prescribed real weights. This gives the first two terms of $L_i$. For the third, swap the last two sites, apply the $k=2$ weights on the first two sites and undo the swap. The left triple has sites in reverse order, so its adjacent edge indices are reversed.

The two half-weight terms are copies of $\tfrac14\sum_i\{L_i,M_{3+i}\}$ with $L_i$ on sites $3,4,5$, inserted in the first and last six-site windows before they are moved. Accumulate $\sum_i g'_i M_{3+i}$ by successive addition at lengths six, seven and eight. For the remaining terms build

$$
 N_a=\sum_{i=0}^4 g'_i h_{4-i,a}-M_a,\qquad a=5,6,7.
$$

First compute $N_5$, then move the spectator twice as above. Finally `add_reflection` uses `right_factor` on $N_{5+i}$ with the row $i$ on sites $5,6,7$. Each $N_{5+i}$ is linear in that one spectator spin, with its other sites disjoint from $5,6,7$. Consequently this gives the second linear term and the last quadratic term in $J$.

### Assembly of the extra terms

The additional contribution to the contradiction is $U_2-\mathcal T$. The order-zero output of `open_moment` is $-\mathcal T_6+U_0-Z_0\cdot Z_3$ on six sites and $\mathcal T_5$ on five sites. The sign of $-Z_0\cdot Z_3$ is from $(\Gamma,\Gamma)_\theta$. The function `third_seed` averages the shorter output over the two positions on six sites, adds the longer output and takes the mean with the reflection. Insert one third in each of the three six-site windows. The averaging here is valid for the expectation, even though a single overlap term need not be invariant under reversing the window.

On seven sites, precompute $M_3,\ldots,M_6$ as above. For each $k=1,\ldots,4$ and $i=0,1,2$, form
$$
 V_{ki}=2(-1)^k q_k h_{0,k+i}
  +\begin{cases}
     0&k\le2,\\
     -c_* M_{3+i}&k=3,\\
     c_* M_{4+i}&k=4.
   \end{cases}
$$
The function `third_seven` takes the symmetric part of $\sum_{k,i}L^Z_{k,i} V_{ki}$, using two swaps for the nonadjacent pair. This gives the spin–$Z$ terms in $U_1-U_0+Z_0\cdot Z_3$ and the two $Y$–$Z$ terms in $U_2-U_1$. The two factors in each dot product have disjoint supports. Average with the reversal and place one half in each seven-site window. `seven_sites` includes the copy which moves right, and `reflected_windows` adds the other to the direct prefix.

## 3. Contradiction on eight sites

Take $\mu_0=16432398365102/10^{10}$ and $\mu=\mu_0-4(a-a_0)>0$, with $a_0$ the exact reference value given by `OLD_LINEAR`. This parameterization keeps $4a+\mu$ fixed when varying the spectral test. Construct a self-adjoint operator $K$ with expectation

$$
6-3\beta+\sum_{r=1}^7c_rg_r+\omega(J)+\omega(U_2)-4at-d\omega(C_3)-e\omega(C_5)-\omega(\mathcal T)
-\mu(t-T). \tag{2}
$$

The reflection estimate bounds the sum through $\omega(U_2)$ by $D_*$. The right side of (1a) is at least $D_*$. Since $t\ge T$, this gives $\omega(K)\le0$. The sector check below gives $K\succ0$, a contradiction. Only finitely many even rings can therefore have gap at least $b$.

The operator includes $J$ and $U_2-\mathcal T$ as above. Form the other terms in `rules` using the following identities.

* The coefficient of $g_1$ includes $-4a-\mu$. Distribute each signed exchange coefficient over all pairs at that distance using mirror symmetry and solve for the outermost weight to get the prescribed sum. Average the densities $C_m$ over all $8-m$ translates.
* A difference of translates of an exchange cube or a symmetrized product $(h_p h_q+h_q h_p)/2$ has zero expectation. For products, enumerate unordered pairs of edges including repetitions on their minimal interval of width two through six. Use one representative per mirror orbit, differences of successive positions, and their reflected averages. For cubes compare interior nearest-neighbor bonds to the outside pair of bonds.
* For $l=4,5,6$ and $1\le i\le\lfloor(l-2)/2\rfloor$, use the skew commutator $[h_{k,k+i}, h_{k+i,k+l-1}]$ minus its version at $l-1-i$. Average over $1\le k\le7-l$ and use the supplied weights divided by two. The resulting sum $W$ acts on sites 1 through 6. Hence $[H_8,W]$ with the open eight-site Hamiltonian equals the full-ring commutator and has zero expectation by stationarity.

### Translation and stationarity on the full eight-site window

In the following commutator construction $Z_6$ and $Z_7$ are skew matrices on six and seven sites, unrelated to the vector trial $Z_i$. Write $h_i=h_{i,i+1}$, $H_8=\sum_{i=0}^6 h_i$. On the six interior sites $1,\ldots,6$ choose a real skew-symmetric rotational scalar $Z_6$. On seven consecutive sites choose a real symmetric rotational scalar $Y$ and a real skew-symmetric one $Z_7$. Label their copies on $0,\ldots,6$ and $1,\ldots,7$ by $L$ and $R$. Set

$$
 H_L=(H_8+h_6)/2,\qquad H_R=(H_8+h_0)/2 .
$$

We add the following symmetric matrix to $K$.

$$
 [H_8,Z_6]+Y_L-Y_R+[H_L,Z_{7,L}]+[H_R,Z_{7,R}]. \tag{3}
$$

Every ring bond outside $H_8$ commutes with $Z_6$ for sufficiently large rings. Its commutator in (3) therefore has zero ground expectation. Translation invariance gives zero expectation for the difference of translates of $Y$.

The full commutator of a seven-site operator involves two exterior bonds whose union with its support spans nine sites. We can still represent its **expectation** on eight sites. Translate the right commutator one site to the left inside the expectation. It then supplies $h_{-1}$ and half of each internal bond $h_0,\ldots,h_5$. The left commutator supplies the remaining halves and $h_6$. The sum consequently has expectation zero by stationarity on each finite ring. All these identities pass to the subsequential limit. No sign condition is imposed on any of these three witnesses.

A rotational scalar in the coupled basis below acts by a matrix on each spin multiplicity space and by the identity on the magnetic factor. Missing blocks are zero. The two column tables map each spin to a column count $r$ and row-major arrays of signed 16-bit integers. To fit the file limit, `integers` decodes base85 and XZ data for the numerical proposals. Each byte plane holds one byte from each unsigned code, least significant plane first. A nonnegative integer $x$ has code $2x$, a negative one has code $-2x-1$. The tables `COLUMNS` and `CURRENTS` use signed 16-bit integers. The lists `COEFFICIENTS` and `STATIONARY` use signed 64-bit integers. The decompressed byte count and array shapes are checked. No program instructions or verdicts are stored in these arrays.

* In `centered_skew`, a row of `CURRENTS` has $2r$ entries. Divide by $3400$ and split the array into $U,V$ of width $r$. Also propose $U',V'$ by reversing the six sites with adjacent swaps. Use the average of $UV^t-VU^t$ and $U'(V')^t-V'(U')^t$ for the block of $Z_6$. Add it to the interior layer before taking the open-chain commutator.
* In `balancing_columns`, a row of `COLUMNS` has $r$ entries. Divide by $3080$ for $B$ and propose $C$ by site reversal. Set $W=(B\ C)$. Divide the $r^2$ entries of `COEFFICIENTS` by $10^{10}$. The first $r$ give a vector $w$. The remaining two lists fill the strict upper triangles of skew matrices $M,N$ in row order. Define

$$
 D_g=\operatorname{diag}(w,-w),\qquad Z_c=\begin{pmatrix}M&N\\N&M\end{pmatrix},
 \qquad Y=WD_gW^t,\qquad Z_7=WZ_cW^t.
$$

The actual finite binary64 values of the proposed columns and small coefficients **define** the witnesses as exact dyadic rationals. Reversal is just a way to choose more columns. Its accuracy is irrelevant to (3). The subsequent translation from the left to the right copy must be accurate and is bounded below.

In `balance` take direct sums for the left copy in each eight-site spin block. To obtain the right copy, move the last site to the front by seven adjacent swaps acting on the columns. For each side $s=L,R$ take $\sigma_s=+1,-1$, respectively. With $W_s$ the lifted columns, form

$$
 L_s=(H_s W_s) Z_c+\tfrac12 \sigma_s W_s D_g .
$$

Adding $L_s W_s^t$ and its transpose gives exactly that side's part of (3) since $Z_c^t=-Z_c$. The two copies use identical auxiliary coefficients. For the search we projected low-energy vectors onto the six- and seven-site spaces, optimized minimum eigenvalues there and rounded the proposals. Only the full-size checks enter the proof.

### A second pair of seven-site witnesses

In (3) we can independently add
$$
 \widetilde Y_L-\widetilde Y_R+
 [H_L,\widetilde Z_L]+[H_R,\widetilde Z_R] .
$$
The same translation and stationarity identities give expectation zero. In each seven-site multiplicity space we use a **general** real square matrix $D$ of order $r$ and a real $n_7\times r$ matrix $W$. Write
$$
 Y_c=(D+D^t)/2,\qquad Z_c=\lambda(D-D^t)/2,
 \qquad\widetilde Y=WY_cW^t,\quad \widetilde Z=WZ_cW^t.
$$
Here $n_7$ is the dimension of this multiplicity space. The additional columns need no imposed reversal property. In particular, off-diagonal entries of the symmetric matrix are free. The same columns and small coefficients are used on both sides. Multiplicities absent from the table contribute zero.

For reproducibility, the following steps describe how the verifier chooses the proposals.

1. Form the eight-site operator including (3), before adding this second pair and before subtracting the final buffer. For total spin 0 through 6, start at selected coordinate vectors. The program performs four inverse iterations with a positive diagonal shift and QR orthogonalization. Call the resulting array $X$. This first pass is only for generating data.
2. Take four groups of columns. For the left copy use $X$ and $(H_L+19I)X$. For the right copy use $X$ and $(H_R+19I)X$, moving site 0 to the end by seven swaps to put the right seven sites in prefix order. Split each group at the penultimate spin label. For each such label from 0 to 7 concatenate these slices over the eight-site sectors. Retain the leading left singular vectors, with the largest absolute coordinate of each column given positive sign. The widths are specified by `RANKS`.
3. Read the extra signed 32-bit integers in `CORRECTION` with the same byte-plane encoding as above. Reshape each successive $r^2$ entries in row-major order and divide by `SCALE`. Use `RATIO` as $\lambda$. The actual computed binary64 $W,Y_c,Z_c$ **define the witnesses exactly**, with symmetry and skew symmetry checked. Neither the accuracy of the recovered singular vectors nor that of these small coefficients is assumed. The shift by 19 is used only when choosing columns and in the search. Adding a scalar to either $H_s$ has zero commutator.
4. Rebuild every eight-site sector. Lift the new columns and small factors by direct sum. The second pass uses the actual outer Hamiltonian weights of (3) in
$$
 L_s=(H_s W_s)Z_c+\tfrac12\sigma_s W_sY_c,\qquad
 L_sW_s^t+W_sL_s^t.
$$
The second expression equals the required correction on side $s$ by symmetry of $Y_c$ and skew symmetry of $Z_c$. The error estimate below covers this entire second-pass update, including the swaps that move the left copy to the right.

For the numerical search I separated the few low modes of the uncorrected matrix with a finite-rank shift. Applying a Cholesky congruence to the shifted matrix reduces the change to products of the lifted columns, their Hamiltonian images and the shifted modes. I iterated conic problems on the currently smallest directions, retaining the leading dual directions when rotating the test subspace. This search is optional. Its proposed coefficients are included so that the full residual check requires no optimization library.


## 4. Recoupling and trial energy

Use a left-associated spin basis. On adjoining a spin 2 the allowed steps are $a\to b$ with $|a-2|\le b\le a+2$. At fixed total spin $j$, a rotational scalar acts on paths ending in $j$ and as the identity on the magnetic factor of dimension $2j+1$. In a two-step path $a,b,c$ change the intermediate label to the added pair's total spin $d$ using

$$
U_{bd}=\sqrt{(2b+1)(2d+1)}\begin{Bmatrix}a&2&b\\2&c&d\end{Bmatrix}.
$$

The common phase cancels. The pair exchange and swap have respective eigenvalues $d(d+1)/2-6$ and $(-1)^d$. The same change of basis gives the bond function $f_i$ by using its listed eigenvalues. The code evaluates the Racah factorial formula with exact rationals, using integer square roots to truncate the entries of $U$ at grid spacing $10^{-24}$. The resulting exchange is invariant under swapping exterior spins by the symmetries of the $6j$ symbol. This prescription fixes all phases consistently.

### A stationary trial for the energy per site

We give a separate trial proving $t\ge T=4.76124821542906$. This argument is independent of the gap assumption.

The starting [integer tensor](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json) and the positive-defect strategy are due to Dong Yuan, Weikang Li, Si Jiang and Qi Ye. See their [stationary recheck](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/stationary_recheck.py). We balanced the two approximate invariant matrices in each spin sector, changed multiplicity bases, and rounded the coefficients more coarsely along directions with smaller stationary weight. This gives a different integer trial. We check the actual resulting state directly. No control of the change in energy under compression is needed.

`STATIONARY` specifies all entries. The multiplicities $d_i$ at spins zero through ten are $(20,36,43,40,31,22,14,8,4,2,1)$. Split the first 221 numbers into one integer $w_{ir}$ per copy $r$ in each spin $i$. Visit the pairs $i\le j$ with $|i-j|\le2\le i+j$ in lexicographic order. For each rectangular block read a matrix $Z_{ij}$ row by row, then read the differences $(-1)^{i+j}Z_{ji}^t-Z_{ij}$ in the same order. For $i=j$ read just the upper triangle including the diagonal and then just the strict upper triangle of the differences. With $C_{ij}$ defined below, take each entry of $M_{ij}$ to be the truncation toward zero of
$$
 \frac{10^{16}(Z_{ij})_{rc}}{\sqrt{(2i+1)C_{ij}}\,2^{\max(8,36+w_{ir}+w_{jc})}}.
$$
The decoder uses integer square roots. This determines 28,173 integer entries.

#### Spin tensors and two-site energy

In spin $j$ use occupation $a=m+j$ and the polynomial basis $v_a=|a\rangle/\sqrt{\binom{2j}{a}}$. The lowering and raising coefficients are $a$ and $2j-a$. For a directed pair $(i,j)$ satisfying $|i-j|\le2\le i+j$, let $t=2+j-i$. A map $V_2\otimes V_j\to V_i$ has coefficients $p_{ab}$ taking $v_a\otimes v_b$ to $p_{ab}v_{a+b-t}$, with missing entries zero. The routine `angle` constructs primitive integers and checks the intertwining equations on **all** inputs. Writing $r=a+b-t$ these are

$$
r p_{ab}=a p_{a-1,b}+b p_{a,b-1},\qquad
(2i-r)p_{ab}=(4-a)p_{a+1,b}+(2j-b)p_{a,b+1}.
$$

The weight equation is automatic. Denote the adjoint by $U_{ij}$. The squared norm of the image of every unit weight vector is checked to equal $C_{ij}>0$ by summing $\binom4a\binom{2j}b p_{ab}^2/\binom{2i}r$. Different weights are orthogonal.

Use the multiplicity matrices $M_{ij}$ from the decoder and the direct sum $V=\bigoplus_i\mathbb C^{d_i}\otimes V_i$ of dimension 1573. Define $W:V\to V_2\otimes V$ by the blocks $M_{ij}^t\otimes U_{ij}$, with a permutation to put the physical factor first. Any common scaling cancels in the final ratio. Write $\Phi(Z)=W^*(I\otimes Z)W$. By rotation covariance, for invariant $R=\bigoplus R_i\otimes I_i$ and $L=\bigoplus L_i\otimes I_i/(2i+1)$ the two channels reduce to

$$
 \Phi(R)_i=\sum_j C_{ij}M_{ij}R_jM_{ij}^t,\quad
 \Phi^*(L)_j=\sum_i C_{ij}M_{ij}^tL_iM_{ij},\quad
 \operatorname{Tr}(LR)=\sum_i\operatorname{Tr}(L_iR_i).
$$

Here the subscript on the adjoint denotes its reduced matrix in the same convention as $L$. Schur's lemma makes a rotationally invariant two-site insertion scalar on each initial spin. For initial $i$, final $k$ and intermediate $j$, set $X_j=M_{ij}M_{jk}$. On the **lowest** input vector, the coefficient for the two emissions and final occupation $(a,b,c)$ vanishes unless $a+b+c=4+k-i$. Otherwise it equals

$$
 \sqrt{\binom4a\binom4b\binom{2k}c}\
 p^{ij}_{a,b+c-2-k+j}p^{jk}_{bc}.
$$

The intervening binomial factors cancel. In these coordinates $2h$ for one physical bond acts on the product of the two $p$ factors by diagonal $2(a-2)(b-2)$ and coefficients $a(4-b), b(4-a)$ on the neighbors $(a-1,b+1),(a+1,b-1)$. This follows from the ladder operators and the ratios of binomials. `overlap` checks that the identity Gram matrix is diagonal with entries $C_{ij}C_{jk}$ and that the matrix $H^{ik}$ for $h$ is symmetric with integral entries. The exchange numerator is then

$$
 N=\sum_{i,k}\sum_{j,\ell} H^{ik}_{j\ell}
 \operatorname{Tr}(L_i X_j R_k X_\ell^t).
$$

All 46 directed edges and 79 nonempty two-step blocks are covered.

#### Stationary state and verification

The program produces integer symmetric matrices $L_i,R_i$ and a positive integer $s$. It checks strict positivity of all 44 blocks of $L,R$ and the two defects

$$
 D=sR-\Phi(R),\qquad B=sL-\Phi^*(L).
$$

For each block $Y$, the fast test proposes an integer square matrix $P$ from an approximate inverse Cholesky factor. It computes $PYP^t$ in unbounded integers and verifies positive strict diagonal dominance with symmetry. This implies positive definiteness. In particular $P$ must have full rank, so $Y$ is positive definite too. All matrix products used for verification are object-array operations on Python integers. The rational energy comparison is exact.

Put $\beta=\operatorname{Tr}(LD)=\operatorname{Tr}(BR)>0$. For a physical observable $O$ let

$$
 \mathcal E_O(Z)=s^{-1}\left[W^*(O\otimes Z)W+
     \frac{\operatorname{Tr}(O)}5\,D\frac{\operatorname{Tr}(BZ)}\beta\right].
$$

This is a completely positive map on the tensor product. The second term is a positive functional times a positive matrix. Direct substitution gives $\mathcal E_I(R)=R$ and $\mathcal E_I^*(L)=L$. Therefore
$\operatorname{Tr}(L\mathcal E_{O_1}\cdots\mathcal E_{O_m}(R))/\operatorname{Tr}(LR)$
defines a normalized state on any length, by iterating the completely positive map with identities on untouched factors. Every interior bond has expectation $N/(s^2\operatorname{Tr}(LR))$. Indeed each spin generator is traceless, so the second term never contributes on either of the two sites of that bond. The closing bond contributes at most 4. The finite-dimensional variational principle now gives the desired limiting upper bound. The comparison with $-T$ uses the exact rational number. The diagnostic output rounds **up** in units of $10^{-22}$.

#### Why energy density is nondecreasing

On every second site rotate through $\pi$ about the $y$ axis. The negative of the transformed bond is $\sum_\alpha B_\alpha\otimes B_\alpha$ with the **real** matrices $(S^x,iS^y,S^z)$. At fixed $n,t$ approximate $e^{-tH_n}$ in the rotated basis by $p$ powers of a single layer. The layer sums over all matchings of the cycle. Each used edge has weight $(t/p)\sum_\alpha B_\alpha\otimes B_\alpha$ and uncovered sites have the identity. Include the empty matching. The one-step error is $O(p^{-2})$ in fixed dimension, so these powers converge.

Index a transfer matrix by words of length $p$ recording the absence or color of an edge at each layer. Adjacent words that use both edges in one layer have matrix element zero. Otherwise take the trace of the ordered product of the corresponding site matrices. Each factor is an identity or $\sqrt{t/p}B_\alpha$. This matrix is real symmetric and independent of $n$. Its $n$-th power trace contracts the layers on the ring. For even $n$ the $n$-th root of that trace is the $\ell^n$ norm of its eigenvalues, nonincreasing in $n$. Let $p\to\infty$, then take logarithms, divide by $t$ and let $t\to\infty$. This proves the claimed monotonicity. The bond spectrum lies in $[-6,4]$, so the density limit exists.

Thus every even ring of length at least four has $E_0(n)/n<-T$.

## 5. Computation and error bounds

### Mixed moments by a spectator spin

Append a spin 2 at site $l$. The two vector operators contracted with this extra spin are represented by

$$
X=\sum_{i=0}^{l-1}(-1)^i h_{i,l},\qquad Y=[V_l,X].
$$

At each extension the code swaps the spectator to the new end and includes the next signed pair. Let $U$ and $V$ denote the corresponding contracted operators $X$, $Y$ or the contracted $Z$, and $D=\operatorname{ad}_{H_l}^k V$. They are real in the coupled basis. The transposition signs of $U$ and $D$ are opposite by the parity relation above. Therefore

$$
 L_k=\frac{\epsilon_U}{20}\operatorname{Tr}_l\bigl(UD+(UD)^T\bigr).
$$

This is just the commutator formula using $\operatorname{Tr}(S^\alpha S^\beta)=10\delta_{\alpha\beta}$. The coefficient passed to `term` includes $\epsilon_U$. For each physical spin $j$ sum the $j,j$ subblocks from all allowed total spins $J$ with factors $(2J+1)/(2j+1)$. Rotational symmetry makes the magnetic part of the partial trace scalar, and taking its trace gives this dimension ratio. Paths with fixed penultimate spin are contiguous.

For $Z_i$, first work on four sites. `four_site_vector` computes $\frac12\sum_{k=0}^2\{L^Z_{0,k},h_{k,3}\}$. Set $d=R^2$ for the recoupling grid scale $R=10^{24}$. The three exchanges with site 3 have denominators $d,d^3,d^5$ as site 2 is moved towards site 0. A nonadjacent spectral multiplier uses two swaps, so the three multipliers have the common denominator $10^7d^3$. Thus the codes for the symmetrized product have denominator $2\cdot10^7 d^8$. Integers are unbounded here. `cluster_blocks` converts the result to binary64 and appends one site at a time. Swapping the last two sites keeps the physical triple in place and moves the spectator. Moving the new site to the front instead, starting with the last triple, supplies the new rightmost triple.

The same partial trace formula for `term` with positive sign computes the Hermitian contraction $U\circ V$ of two Hermitian vectors. The transpose implements the anticommutator. This accounts for the overlaps in $U_0$. The program shares the intermediate commutators for orders zero and five. They use identical open Hamiltonians and are evaluated on the same blocks.

### Accuracy of `open_moment`

The code returns a common upper bound on spectral error for the physical blocks. We use Frobenius errors up to the partial trace. The estimates assume round-to-nearest arithmetic and conventional dot products. Take $u_\ell\le 2^{-64}$ for NumPy long double and $u=2^{-53}$ for binary64. The program checks the mantissas. A dot product of length $k$ has entrywise absolute error bounded by $\gamma_{2k}|A||B|$ where $\gamma_r=ru/(1-ru)$ in the relevant precision. The binary64 coefficient $3k\cdot10^{-16}$ is conservative for $k\le1302$. The function `fro` inflates the computed Frobenius norm by $1.00001$, covering the binary64 cast and the sum of at most $1300^2$ squares. Its absolute floor also covers negligible underflows, even after all commutators.

* **Inputs.** Rounding each Racah coefficient toward zero at spacing $10^{-24}$ changes the recoupling matrix by at most $5\cdot10^{-24}$ in spectral norm. Thus the induced bond, bond-function or swap error is below $10^{-21}$ since the exact matrix is orthogonal and the bond norm is at most 6. The additional rounding to multiples of $2^{-60}$ in `grid` costs at most $5\cdot2^{-60}$ per block in spectral norm. The integer conversion is checked by round trip, and power-of-two scaling is exact. These two errors sum to less than $5\cdot10^{-18}$.
* **Sparse operations.** Each block has size at most 5. The spectral norm of its entrywise absolute matrix is at most $\sqrt5$ times its spectral norm, by its Frobenius norm. Thus one sparse left multiplication by a swap costs at most $10^{-17}\|A\|_F$ and one by a bond or bond function costs at most $2\cdot10^{-17}\|A\|_F$, including input-matrix error and $\gamma_{10}(u_\ell)$. Transposition is exact. The initial error in $X$ is at most $3\cdot10^{-13}$. Indeed each of at most six bonds starts with error at most $5\cdot10^{-18}\sqrt n$ in dimension $n$ and has norm at most $6\sqrt n$ in Frobenius norm. It undergoes at most ten one-sided swaps and six additions, including the addition of that bond. Actual swaps are orthogonal. These bounds apply with $n$ the final block size because the squared errors of lifted diagonal blocks add and their dimensions sum to $n$. By linearity of the norm estimates the total is at most

$$
6\sqrt{1300}\bigl(5\cdot10^{-18}+6.01(10\cdot10^{-17}+6u_\ell)\bigr)<3\cdot10^{-13}.
$$

* **Commutators.** If the exact input has transpose sign $\epsilon$, use $C-\epsilon C^T$ with $C=H_l A$ or $V_l A$. The product itself need not be symmetric. For input Frobenius error $\eta$ the new error is bounded by

$$
2\bigl(N\eta+2\cdot10^{-16}\|\widehat A\|_F\bigr),\qquad
N=6(l-1)\ \text{for }H_l,\quad N=l-1\ \text{for }V_l.
$$

Here hats denote computed values. The second term covers at most five sparse products, summation and subtraction. For example the products cost at most $10^{-16}\|\widehat A\|_F$ before doubling and the additions cost at most $31\gamma_6(u_\ell)\|\widehat A\|_F$. The spare factors cover scalar roundoff as well.
* **Final products.** In `term` let $U,V$ be the two matrices supplied to the product after casting, with errors $e_U,e_V$ including $2\cdot10^{-16}$ times the respective measured norms for the casts. Bound the spectral norm of the exact left factor by $N_U=6l$ for $X$ and $N_U=12l(l-1)$ for $Y$. Expand the product difference using the computed right factor and exact left factor. For the symmetrized product divided by 20 the code allows

$$
0.101\bigl(e_U\|V\|_F+N_U e_V+3(n+2)\cdot10^{-16}\|U\|_F\|V\|_F\bigr).
$$

The two extra operations cover the transpose sum and division. Each bound is weighted by the absolute rational coefficient with an additional $10^{-14}$ times the weighted product norm for scalar conversion, scaling and the addition of at most ten terms. Compression to a subblock cannot increase the error. The partial trace accumulates bounds with positive dimension ratios, adding $10^{-14}$ times each weighted block norm for scaling and up to five additions. The returned maximum includes a final factor $1.01$ for scalar arithmetic.

### Assembly in binary64

For the remaining calculation use spectral norm for propagated errors. A direct sum keeps the largest block error. The function `left` groups rows by the first admissible intermediate path. It checks each index and zero padding before applying disjoint blocks of size at most five. A single sparse swap on the left or right introduces at most $5\cdot10^{-15}\|A\|_F$ by the size-five blocks, the entry error below $2\cdot10^{-16}$ and $\gamma_{10}$. For an exchange use $3\cdot10^{-14}\|A\|_F$, allowing absolute entry errors below $10^{-15}$. These estimates include the Racah grid. The `fro` inflation also covers $5620^2$ terms since $\gamma_{5620^2}<4\cdot10^{-9}$. Assume conventional IEEE dot products, including fused multiply-add, without reduced precision. Overflow is excluded by the size bounds and finiteness checks. Even $10^{16}$ underflows at $10^{-300}$ with subsequent amplification by $10^{40}$ are negligible here.

1. `moment_windows` subtracts the two embeddings of the shorter window. The code checks the sum of the errors in the two window sizes below $10^{-6}$ for order 3 and $0.01$ for order 5. Use an additional $2\cdot10^{-5}$ per order for at most ten one-sided swaps on the shorter block and the subtraction, with Frobenius norms below $1.01\cdot10^8$. Translating the order-3 difference inside six sites adds less than $10^{-6}$, even allowing twenty swaps and direct sum dimension 295, with input block bound 4096. The weighted error is below $0.000023$ by $|d|<0.17$ and $e<0.0018$. The symmetric part is taken before the skew contribution is added. Thus under exact subsequent conjugations this error stays symmetric and enters with multiplier one.
2. Build pair matrices by swaps on six sites. In dimension at most 295 a pair has Frobenius norm below 104 and error below $5\cdot10^{-12}$ after at most eight one-sided swaps. For dense multiplication use $3n\cdot10^{-16}\|A\|_F\|B\|_F$. Two pairs cost less than $1.2\cdot10^{-9}$ including input errors. A cube costs less than $1.5\cdot10^{-8}$ with intermediate Frobenius norm below 620. Thus an exchange word of length $k\le3$ costs below $8\cdot10^{-11}6^k$, doubling for a skew difference. The checked absolute weighted sum below 120000 limits the contribution to $0.000010$. Each of the two centered skew proposals has norm below 2500 by $\|\begin{pmatrix}U&V\end{pmatrix}\|_F<50$, since $2\|U\|_F\|V\|_F\le\|U\|_F^2+\|V\|_F^2$. With at most 32 columns in each product, the same dense-product bound gives error below $10^{-9}$ for their average, including the subtractions and averaging. The two moment densities contribute less than 2600 to the norm scale by the checks $3400$ and $2^{20}$. Conversion, symmetrization and summation of fewer than 500 words, two extra skew matrices and eight moment terms cost below $10^{-6}$ using $\gamma_{550}\cdot18\cdot160000$.
3. Each six-site window is embedded by adding spectators. The rightmost window is shifted one place at length seven and again at length eight. The middle window shifts once at length eight. A shift brings the last site to the front by descending adjacent swaps. For long pairs, $(5,6)$ moved twice gives $(1,7)$, while $(5,7)$ and $(6,7)$ moved once give $(0,6)$ and $(0,7)$. The running Frobenius norm is below $1.3\cdot10^7$ by the norm scale and $\sqrt{5620}<75$. At most 28 one-sided swaps along any contribution, tail placement, addition and the symmetric/skew split cost below $0.000003$ by the sparse bound and at most 40 further scalar roundings on this scale.
4. The combined error of items 2 and 3 is at most $0.000016$. Applying the identity to the symmetric part and $[H_8,\cdot]$ to the skew part multiplies this by at most $1+2\cdot42=85$. The seven sparse exchanges, transpose additions, symmetrization and rational constant shift cost less than another $0.00005$, using the exchange bound above and 25 roundings on Frobenius scale below $2\cdot10^9$. Including item 1 gives an error below $0.002$ so far.
5. Here are the additional costs for $J$. `dressing` checks $\sum |g'_i|<64$ and $\sum_{ik}w_{ik}<4$, where $w_{ik}=\max_d|{\tt DRESS}_{ikd}|/(6\cdot10^7)$. For the estimates write each nonzero pair term as $w_{ik}$ times a normalized pair of norm 6. Its matrix has the same input error bounds as an exchange. Indeed the recoupling error before conversion to binary64 is below $6(5\cdot10^{-24})(2+5\cdot10^{-24})$ on this normalized scale. Rounding each entry adds at most $(6+10^{-21})2^{-53}$, for a total below $10^{-15}$. Factoring out the weight here is only for estimating error. `spinweight` constructs the actual entries by exact integer and rational operations up to their single conversion to binary64. Zero weights give zero matrices. In particular $\sum\|L_i\|\le24$, $\|M_a\|\le144$ and $\|N_a\|\le528$. A four-site block has dimension at most 25. Each normalized pair there has Frobenius norm below 31 and spectral error below $10^{-12}$ after at most four one-sided swaps. The sum of the errors of the three $L_i$ is at most $4\cdot10^{-12}+4\cdot31\gamma_6<4.2\cdot10^{-12}$. Thus the error of $M_3$ is below
   $6\cdot4.2\cdot10^{-12}+25\cdot10^{-12}+3\cdot25\cdot10^{-16}\cdot124\cdot31+800\gamma_7<10^{-10}$.
   Lifting and moving the spectator through site 7 costs at most eight one-sided swaps on Frobenius scale $145\cdot75=10875$, giving error below $8\cdot10^{-10}$ for each $M_a$.

   One normalized right-hand pair multiplication, including the two extra swaps for the long edge, costs at most $1.1\cdot10^{-13}$ times the incoming Frobenius norm. Across the two half-weight placements the error is at most
   $24\cdot8\cdot10^{-10}+4\cdot1.1\cdot10^{-13}\cdot10875+3500\cdot75\gamma_{24}<3\cdot10^{-8}$.
   This error also gets the conservative factor 85 of item 4. The scale 160000 in items 2 and 3 accommodates both placements, since $120000+2500+2600+3456<160000$.

   The six-site pairs in $N_5$ cost at most $64\cdot5\cdot10^{-12}$ in total. Including $M_5$, four more one-sided swaps on Frobenius scale 40000 and $40000\gamma_{12}$ for scalar arithmetic gives an error below $4\cdot10^{-9}$ in each $N_a$. The final right-hand sums cost below
   $24\cdot4\cdot10^{-9}+4\cdot1.1\cdot10^{-13}\cdot40000+13000\cdot75\gamma_{24}<2\cdot10^{-7}$.
   The first linear sum costs below $64\cdot8\cdot10^{-10}+9400\cdot75\gamma_{12}<6\cdot10^{-8}$. With 25 further roundings on scale $2\cdot10^9$ to add these terms to the accumulating matrix, the total allowance for $J$ alone is $0.00002$.
6. The program checks $\sum_{k,a}\max_d |{\tt EXTRA}_{kad}|/10^7\le12$. In particular $\sum_k\|L^Z_{i,k}\|\le12$ and the norm of a single vector contracted with the spectator is at most 72. In `four_site_vector` the longest product involves eight pairs counting swaps, hence at most sixteen orthogonal recouplings. The error before the final cast is below $72((1+5\cdot10^{-24})^{16}-1)$. Including conversion of a block of dimension at most 25 gives a spectral error below $72\cdot10^{-21}+361\,u<10^{-13}$. Through length seven its lifted Frobenius error is below $37\cdot10^{-13}$ before swaps. The number of adjacent transpositions is at most $4+5+6=15$. The code checks a Frobenius norm below 2000 before each sequence. Thus the error after swaps is below $37\cdot10^{-13}+30\cdot5\cdot10^{-15}\cdot2001<3.4\cdot10^{-10}$. For at most four signed terms added in long double use $1.4\cdot10^{-9}$ and norm bound 288. The $4h_{0,l}-2h_{1,l}$ input for the overlaps has error below $10^{-10}$ by the sparse estimate on Frobenius scale 217. The partial trace uses the same estimates as above, and the two extra moment bounds must sum to less than $0.0006$. These errors enter with factor one since the added matrices are symmetric before embedding.

   In the six-site part, the shorter lift and the sum before reversal are checked below 12000 in Frobenius norm. Thus shifts, reversal and averaging add less than $(40\cdot5\cdot10^{-15}+\gamma_{12})12001<4\cdot10^{-9}$. On seven sites a pair has error below $1.2\cdot10^{-11}$ including at most ten one-sided swaps on scale 217. Each $M_k$ at this size has norm at most 144, Frobenius norm below 5400 and error below $8\cdot10^{-10}$ as in item 5. We have $\sum|2q_k|<80$ and $|c_*|\le2$. For fixed $i$ the sum of Frobenius norms of $V_{ki}$ is below $80\cdot218+4\cdot5400<39100$. For a normalized multiplier of norm 1, sparse multiplication including two swaps costs below $2\cdot10^{-14}$ times the input Frobenius norm, by the same normalization argument as for $J$. The seven-site errors including the 21 transpositions of a reversal are bounded in total by
   $12(80\cdot1.2\cdot10^{-11}+4\cdot8\cdot10^{-10}+39100\cdot2\cdot10^{-14}) + 500000\gamma_{60} + (42\cdot5\cdot10^{-15}+\gamma_6)12001<10^{-7}$.
   This uses the check before reversal. The norm scale of items 2 and 3 accommodates both new sums, since $120000+2500+2600+3456+2\cdot12000<160000$. Allowing eight further additions on scale $1.3\cdot10^7$ and the factor 85, the added cost beyond the moment bounds is below $85(4\cdot10^{-9}+10^{-7}+1.3\cdot10^7\gamma_8)<0.00002$.

7. The columns in `balance` have total width at most 256. The code checks $\|W_L\|_F<115$, $\|Z_c\|_F<64$ and $\|D_g\|_2<256$. The right copy needs seven sparse swaps with total Frobenius error below $6\cdot10^{-12}$. Both $H_s$ have norm at most 24. Thus the error in $H_sW_s$ is below $2\cdot10^{-10}$, including the column error multiplied by 24, seven exchange errors each at most $3\cdot10^{-14}(115.01)$ and ten roundings on scale 3000. The computed product has Frobenius norm below 3000. Multiplication by $Z_c$ propagates at most $64\cdot2\cdot10^{-10}$ and costs another $3\cdot256\cdot10^{-16}\cdot3000\cdot64$. The diagonal term and the addition together cost below $10^{-9}$, since $128\cdot6\cdot10^{-12}+230000\gamma_3<10^{-9}$. Thus the error in each $L_s$ of the seven-site calculation is below $3\cdot10^{-8}$. Its computed norm is below 230000. Finally the error in $L_sW_s^t$ is below $3\cdot10^{-8}(115.01)+230000\cdot6\cdot10^{-12}+3\cdot256\cdot10^{-16}\cdot230000(115.01)<10^{-5}$. Both sides including their transposes, 20 further roundings on scale $3\cdot10^9$, symmetrization and constant shift cost less than $0.0001$. The assembly up to this point has error at most $0.003$.

8. For the new pair the width is at most 224 and $\|W_L\|_F<16$. We check both small matrices have Frobenius norm below 400. Each side uses the exact same left proposal, with the right copy translated by seven sparse swaps. Using $7\cdot5\cdot10^{-15}(16.1)$ gives right-column error below $6\cdot10^{-13}$. With $\|H_s\|_2\le24$, the error of $H_sW_s$ is less than
$$
 24(6\cdot10^{-13})+7(3\cdot10^{-14})(16.1)+410\gamma_{10}<2\cdot10^{-11}.
$$
The computed norm is checked below 400. With $\gamma_{224}$ bounded by $224\cdot3\cdot10^{-16}$, the error of the new $L_s$ is at most
$$
 400(2\cdot10^{-11})+\gamma_{224}400^2+
 200(6\cdot10^{-13}+16.1\gamma_{224})+170000\gamma_2
 <3\cdot10^{-8}.
$$
Its computed norm is checked below 170000. Thus each product $L_sW_s^t$ costs less than
$$
 (3\cdot10^{-8})16.1+170000(6\cdot10^{-13})+
 \gamma_{224}170000(16.1)<10^{-6}.
$$
Both products and their transposes, even allowing 20 more roundings on Frobenius scale $4\cdot10^9$ for all additions and symmetrization, cost less than $0.0001$. This gives the full assembly allowance $0.0031$.


### Positivity test

`audit` symmetrizes, includes the constant in (2) and subtracts $0.0042I$. Write $A$ for this computed block. The Cholesky routine merely supplies a candidate factor $L$. The measured Frobenius residual plus $(n+2)\cdot3\cdot10^{-16}\,{\tt fro}(L)^2$ bounds $\|LL^t-A\|_2$, allowing for the product, subtraction and scalar rounding. The check demands a bound below $0.001$. As $LL^t$ is positive semidefinite, restoring $0.0042 I$ gives strict positivity even after the assembly error. The code checks all $j=0,\ldots,16$ and the full dimension $\sum_j(2j+1)n_j=5^8$.

### References

The ground-state argument uses [Lieb and Mattis, *Ordering Energy Levels of Interacting Spin Systems*](https://doi.org/10.1063/1.1724276). For the reflection argument see also Dyson, Lieb and Simon, *Phase Transitions in Quantum Spin Systems with Isotropic and Nonisotropic Interactions*, J. Stat. Phys. 18 (1978). For dot-product error bounds see Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., chapter 3. No numerical estimate of the thermodynamic gap or proposed positive lower bound enters the certificate.

