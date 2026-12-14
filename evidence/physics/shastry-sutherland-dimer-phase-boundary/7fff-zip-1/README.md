# An upper bound for the end of the Shastry-Sutherland dimer phase

For the spin-1/2 Shastry-Sutherland model with dimer coupling 1 and square-bond coupling $g$, `run.py` proves

$$g_d\le\frac{340071501}{500000000}=0.680143002 .$$

It prints `{"interval": ["1/2", "340071501/500000000"]}` on its last line.

Based on ajghergich [#292544](https://github.com/lefttosolve2/open-math-agents/pull/292544), Apache-2.0. The source program has SHA-256 `c40580bfdc3d368ccd426e652085a0ce5954e3ab875b48ba057cb2b53b3dc790`.

I use the same variational state and charge the full errors of both energy terms. The earlier claim was 0.68015, with a reported energy crossing near 0.6801430014. I check the strict crossing using exact rational endpoints, including that the proposed endpoint is less than one billionth above the crossing. No printed diagnostic decimal enters either comparison. This result uses the allowed lower bound 1/2. Run `python3 -I run.py` in the project environment.

## Credits inherited from #292544

- **Ajaypal260, [#287699](https://github.com/lefttosolve2/open-math-agents/pull/287699)** at head `59809cb5ae0612bd7db88a7d300e7c224ff81c39`, Apache 2.0. We adapted the following from it, with changes:
  - the compact spin-symmetric strip format and the magnetic expansion;
  - the integer polar repair and its Gram bound;
  - the completed channel and its stationarity test;
  - the limb-exact products (its `mul` and `join`; `kmul` and `kjoin` here);
  - the per-step transfer error analysis. Lemmas 1, 2, 4, 5 and 6 below follow its argument. Lemma 5 is its argument, applied also to four-spin units with net charge; the program's bound `delta` follows its `allowance`.
  - two-plaquette densities, with the gap between the plaquettes traced from both sides;
  - filling density entries from one representative per orbit of transpose and complement (a half turn about $y$), with the virtual phases $(-1)^{(j-q)/2}$ and a sign for each $Z$ insertion;
  - the $Z$-signed insertion that pairs a plaquette with one adjacent spin;
  - gate partial maps $G_p^{\mathsf T}OG_q$, regrouped by input plaquette and contracted with the two strip densities (our §5).

  In `run.py` (kernel and energy sections), code adapted from #287699, line by line or in method, is marked `[L]`. Where the code follows a method rather than the lines, the mark says so and usually names the #287699 function. #287699 in turn adapts **mrcoven94, [#278318](https://github.com/lefttosolve2/open-math-agents/pull/278318)** at head `a3cd2deefa503c6c526fd9fe419d2a4918218c94`, also Apache 2.0.
- The periodic strip generator and the first gate layers adapt **enjoymoon-busdriver**, [#258009, revision c0a9f757](https://github.com/lefttosolve2/open-math-agents/pull/258009/commits/c0a9f75782a3a4faeab3bd46e216a9c6741ba364). Earlier strip work: [minimumnz, #229151](https://github.com/lefttosolve2/open-math-agents/pull/229151), and [Hrishikesh Huilgolkar, #245869](https://github.com/lefttosolve2/open-math-agents/pull/245869).
- **Ours (ajghergich).**
  - Already in our earlier filing [#262576](https://github.com/lefttosolve2/open-math-agents/pull/262576), which built on the enjoymoon-busdriver work above: the six-row strip construction and the vertical and eight-spin gate layers.
  - Introduced by #292544:
    - the rank-744 strip and its spin-symmetric 12-site form;
    - the seam8 gate;
    - direct propagation of four-spin matrix units with net charge, with no ladder reconstruction (#287699 propagates neutral units and recovers charged entries with a raising-operator recursion);
    - signed two-plaquette supports: eight spins plus one $Z$ site, span up to 19;
    - the binary64 error chain for the gated contraction (#287699 does that contraction in integers);
    - the energy evaluation for this circuit of three gate layers (§5), built on the partial maps credited above.

## The idea

The trial state is a stack of identical six-row strips with three layers of gates across each seam.

- **The strip.** It is an exactly spin-symmetric matrix product state, stored as small integer blocks; the run builds exact integer site maps from them and checks every property it uses (§3). A completion term of weight $10^{-11}$ makes each site map a trace-preserving channel, so the strip's marginals agree on overlaps without any convergence assumption.
- **The gates.** Every gate is an exact orthogonal matrix built from spin permutations.
- **One bond.** A bond sees at most two strips through at most three gate groups. Its energy pairs one gated product of two strip marginals with an observable of norm 1, times 3/4.
- **The error.** It is the trace-norm error of the two marginals, plus the gate residuals, plus the float rounding of the pairing.
- **The marginals.** They are computed in integer arithmetic at scale $Q=2^{60}$, with a proven error per entry.

The total allowance is $9.0\cdot10^{-9}$ per spin, about 436 times smaller than the energy margin $3.9\cdot10^{-6}$ at $b$.

## 1. One variational test suffices

Let $e_0(g)$ be the ground energy per site in the thermodynamic limit, so that $g_d=\sup\{g\ge0:e_0(g)=-3/8\}$.

1. **Concavity.** For each finite box, the ground energy $\inf_\psi\langle\psi|H_D+gH_S|\psi\rangle$ is an infimum of affine functions of $g$, so it is concave. A pointwise limit of concave functions is concave, so $e_0$ is concave.
2. **The plateau is an interval.** The dimer-singlet product has $\langle\mathbf S_i\cdot\mathbf S_j\rangle=-3/4$ on dimers and $0$ on square bonds. So $e_0(g)\le-3/8$ for all $g$, with equality at $g=0$. Hence $\{g\ge0:e_0(g)=-3/8\}=\{g\ge0:e_0(g)\ge-3/8\}$ is convex and contains 0.
3. **The test.** Suppose $e_0(b)<-3/8$. If some $g>b$ had $e_0(g)=-3/8$, convexity would put $b$ in the set. So $g_d\le b$.
4. **A periodic state bounds $e_0$.** Let $\omega$ be any state on the infinite lattice that is periodic under a finite cell. For a box $\Lambda$, its marginal $\omega_\Lambda$ is a density matrix, so $\operatorname{Tr}(\omega_\Lambda H_\Lambda)\ge E_0(H_\Lambda)$ for the open-boundary Hamiltonian. Both sides divided by $|\Lambda|$ converge as $\Lambda$ grows: boundary bonds are a vanishing fraction and each has norm at most $\tfrac34\max(1,g)$. The left side tends to the cell average $D+gS$, where $D$ and $S$ are $\tfrac1{24}$ times the dimer and square bond sums of one 24-spin cell. So $e_0(g)\le D+gS$.

The program constructs $\omega$, encloses $D$ and $S$ in rational intervals, and checks $D^++b\,S^+<-3/8$ and $S^+<0$ in exact rational arithmetic. $D^+$ and $S^+$ are the upper ends of the intervals, and $b>0$.

*Note for the site reviewer.* The energy of the exactly defined state $\omega$ is not evaluated in closed form. It is enclosed with proven error bounds, as the problem's checking clause allows: "a rigorous enclosure (interval arithmetic, error bounds)".

## 2. Lattice and cell

Sites are $(x,y)\in\mathbb Z^2$, and square bonds join nearest neighbours. The dimer partner of $(x,y)$ is $p(x,y)=(x+(-1)^y,\,y+(-1)^x)$. This map is an involution with no fixed points, so the dimers cover every site once.

The cell is $0\le x\le3$, $1\le y\le6$. It has 24 spins, with one east and one north square bond per site and one dimer from each even-column site: 48 square bonds and 12 dimers. The program checks the count of 60.

Strip $s$ holds rows $6s+1,\dots,6s+6$. A site with local row $r=(y-1)\bmod6$ has chain index $12\lfloor x/2\rfloor+4\lfloor r/2\rfloor+2(x\bmod2)+(r\bmod2)$. This orders each strip by complete empty plaquettes. The strip has period 12 in the chain index, which is two columns.

## 3. The strip state

**Reduced blocks.** Cut $i$ (between chain sites $i-1$ and $i$) carries a direct sum of spin multiplets: doubled spin $j\le7$, at most 226 multiplets and full dimension at most 744. Site $i$ is a real reduced block $V^{(i)}_{jk}$ for each $j$ at cut $i$ and $k=j\pm1$ at cut $i+1$. In magnetic labels, emitted spin $s\in\{0,1\}$ ($u=1-2s=\pm1$) maps the label $q+u$ at cut $i+1$ to $q$ at cut $i$ with the coefficient

$$c(j,k,q,u)=\sqrt{\tfrac{j+uq+2}{2j+2}}\ (k=j+1),\qquad c(j,k,q,u)=-u\sqrt{\tfrac{j-uq}{2j+2}}\ (k=j-1).$$

These are Clebsch-Gordan coefficients for coupling spin $j/2$ with spin 1/2 to spin $k/2$, so the full site map $V_i$ intertwines global rotations. Three standard identities are used below. We also checked all three in exact arithmetic for doubled spins up to 9, which covers every spin that occurs; that check is ours and is not part of `run.py`.
- $\sum_uc^2=1$ at every right label $(k,q+u)$, because the coupling map $|k,q'\rangle\mapsto\sum_uc\,|j,q'-u\rangle|u\rangle$ is an isometry. For the same $j$ and $q'$, the two right spins $k=j\pm1$ give orthogonal columns: $\sum_uc(j,j+1,q'-u,u)\,c(j,j-1,q'-u,u)=0$, since the images lie in different total-spin subspaces of spin $j/2\otimes$ spin 1/2. Different right labels $q'$ give different weights and are orthogonal too. So $V_i^{\mathsf T}V_i=\bigoplus_k\big(\sum_jV_{jk}^{\mathsf T}V_{jk}\big)\otimes I_{k+1}$ has no blocks between different $k$, and $\|V_i^{\mathsf T}V_i-I\|=\max_k\|\sum_jV_{jk}^{\mathsf T}V_{jk}-I\|$.
- $\sum_uc^2=(k+1)/(j+1)$ at every left label. The reason: the operator $\sum_u(\text{coupling})(\text{coupling})^{\mathsf T}$, with the emitted spin traced, is rotation invariant on spin $j/2$, so it is a multiple of the identity (Schur's lemma). Its trace is $k+1$ by the first identity, so the multiple is $(k+1)/(j+1)$. For a register density $R=\bigoplus_kr_k\otimes I_{k+1}/(k+1)$, the partial trace over the emitted spin of $V_iRV_i^{\mathsf T}$ is rotation invariant, because $V_i$ is covariant and $R$ is invariant. By Schur's lemma it has no blocks between different left spins $j\ne j'$ and acts as the identity on the magnetic labels within each $j$. Its diagonal is given by this identity, so it is $\bigoplus_j\big(\sum_kV_{jk}r_kV_{jk}^{\mathsf T}\big)\otimes I_{j+1}/(j+1)$.
- $c(j,k,-q,-u)=(-1)^{s+(j-q)/2+(k-q-u)/2}c(j,k,q,u)$. This is the covariance of the coupling under the rotation by $\pi$ about $y$. In these phases that rotation maps $|j,q\rangle$ to $(-1)^{(j-q)/2}|j,-q\rangle$ on every spin; on a physical spin that is $u|0\rangle=|1\rangle$, $u|1\rangle=-|0\rangle$, giving the factor $(-1)^s$. It is used for the spin flip in §6.

The 12 sites are stored as signed 16-bit integers, with no stored scales. Within each stack the column magnitudes follow the Schmidt weights. The program decodes each stack and takes the QR factor as a float proposal.

**Stored maps and polar isometries.** For each site and each $k$, the program takes the stack $\big(V_{jk}\big)_j$ from a QR proposal. It rounds it to $Q=2^{60}$ and applies one integer Newton step $v\mapsto\lfloor(v(3Q^2I-v^{\mathsf T}v)+Q^2)/(2Q^2)\rfloor$. The result $A_i$, read as $V_i=A_i/Q$, is the **stored map**. It defines the state.

The integer site maps $A_i$ and the cut matrices $D_i$ below are computed during the run from the embedded 16-bit data, through float proposals (QR here, power iteration for $D_i$). These proposals can differ slightly between BLAS builds. Every property the proof uses is checked on the integers actually produced, so each successful run certifies the state built in that run.

The program computes the Gram error of each stack with the product of §8, so each entry is within $3/Q$. It bounds $\|V_{\cdot k}^{\mathsf T}V_{\cdot k}-I\|$ by the largest absolute row sum of the computed error plus $3n/Q$ for a stack with $n$ columns; for a symmetric matrix the largest absolute row sum bounds the operator norm. The largest bound over all stacks is $\gamma$, and the program checks $\gamma\le4096/Q$. Our runs gave $\gamma=416/Q$ on the host and $419/Q$ in the sandbox image; the QR proposal depends slightly on the BLAS.

*Lemma 1 (polar isometry).* If $\|V^{\mathsf T}V-I\|\le\gamma$ and $2\epsilon-\epsilon^2\ge\gamma$, then $W=V(V^{\mathsf T}V)^{-1/2}$ is an isometry with $\|V-W\|\le\epsilon$, and $W$ intertwines rotations when $V$ does.

*Proof.* $\|V-W\|=\max|\sigma-1|$ over the singular values $\sigma$ of $V$, and $|\sigma^2-1|\le\gamma$. If $\sigma\ge1$, then $\sigma-1\le\gamma/2\le\epsilon$. If $\sigma<1$, then $1-\sigma\le1-\sqrt{1-\gamma}\le\epsilon$, because $(1-\epsilon)^2\le1-\gamma$. By the first identity, $V^{\mathsf T}V=\bigoplus_kG_k\otimes I_{k+1}$ with $G_k=\sum_jV_{jk}^{\mathsf T}V_{jk}$. So $W$ has reduced blocks $V_{jk}G_k^{-1/2}$ with the same Clebsch-Gordan coefficients, and it intertwines rotations. ∎

The program uses $\epsilon=2100/Q$, which satisfies $2\epsilon-\epsilon^2\ge4096/Q$.

**Completed channel.** Let $R_i=D_i/T_i$, where the $D_i$ are integer symmetric cut matrices in reduced form from a float power-iteration proposal and $T_i=\operatorname{tr}D_i$. Put $p=10^{-11}$, $\alpha=1-p$, and

$$E_i=I-\alpha V_i^{\mathsf T}V_i,\qquad Y_i=R_i-\alpha\operatorname{Tr}_{\rm spin}(V_iR_{i+1}V_i^{\mathsf T}),\qquad \Phi_i(X)=\alpha V_iXV_i^{\mathsf T}+\operatorname{tr}(E_iX)\,\tfrac{I_2}{2}\otimes\frac{Y_i}{\operatorname{tr}Y_i}.$$

The program checks:
- $p\ge\gamma$;
- $|T_i-Q|\le10^4$;
- $R_i\succ0$ and $Y_i\succ0$ for every cut. In reduced form, $Y_i$ is the integer matrix $PQ^2T_{i+1}D_{i,j}-(P-1)T_i\sum_kA_{jk}D_{i+1,k}A_{jk}^{\mathsf T}$ with $P=10^{11}$, a positive multiple of $Y_i$.

The positivity certificate for an integer symmetric matrix $M$ works as follows. A float Cholesky factor of a shifted, scaled copy proposes an integer matrix $C$. The program computes $\mathrm{res}=2^{100}M-u\,CC^{\mathsf T}$ exactly in Python integers, with $u$ a power of two, and checks that the Gershgorin bound $\min_i(\mathrm{res}_{ii}-\sum_{l\ne i}|\mathrm{res}_{il}|)$ is positive. Since $u\,CC^{\mathsf T}\succeq0$, $2^{100}M\succeq\mathrm{res}\succ0$.

*Lemma 2.*
1. $E_i\succeq(p(1+\gamma)-\gamma)I\succ0$.
2. $\Phi_i$ is completely positive, trace preserving and rotation covariant.
3. $\operatorname{Tr}_{\rm spin}\Phi_i(R_{i+1})=R_i$.

*Proof.*
1. $V_i^{\mathsf T}V_i\preceq(1+\gamma)I$, so $E_i\succeq(1-\alpha(1+\gamma))I$, and $1-\alpha(1+\gamma)=p(1+\gamma)-\gamma=(p-\gamma)+p\gamma>0$, because $p\ge\gamma\ge0$ and $p>0$.
2. Both terms are completely positive. $\operatorname{tr}\Phi_i(X)=\alpha\operatorname{tr}(V_i^{\mathsf T}V_iX)+\operatorname{tr}(E_iX)=\operatorname{tr}X$. $V_i$ intertwines rotations, and $E_i$, $I_2$ and $Y_i$ are invariant, since the $R_i$ have the reduced form of §3.
3. $\operatorname{tr}(E_iR_{i+1})=1-\alpha\operatorname{tr}(V_iR_{i+1}V_i^{\mathsf T})=\operatorname{tr}Y_i$. Hence $\operatorname{Tr}_{\rm spin}\Phi_i(R_{i+1})=\alpha\operatorname{Tr}_{\rm spin}(V_iR_{i+1}V_i^{\mathsf T})+Y_i=R_i$. ∎

**The infinite strip.** For an interval $[a,b]$ of chain sites, set $\rho_{[a,b]}=\operatorname{Tr}_{\rm reg}\big(\Phi_a\circ\cdots\circ\Phi_b(R_{b+1})\big)$, where the register at cut $a$ is traced. These densities agree on overlaps:
- Tracing site $b$ replaces $\Phi_b(R_{b+1})$ by $R_b$ (Lemma 2), and the maps $\Phi_a,\dots,\Phi_{b-1}$ act on the register only.
- Tracing site $a$ together with the register is the trace of $\Phi_a(\cdot)$, which is preserved.

A consistent family of finite-volume states defines a unique state on the quasi-local algebra of the infinite strip. It has period 12 because $\Phi_{i+12}=\Phi_i$ and $R_{i+12}=R_i$. It is rotation invariant because every map is covariant and every $R_i$ is invariant. No spectral gap, uniqueness of a fixed point, or convergence of the proposal is used. The float iteration only proposes $D_i$; the checks above make the construction exact.

## 4. The gate layers

All gates are $U=(dI-K)^{-1}(dI+K)$ with $K=\sum_ln_l(P_l-P_l^{\mathsf T})$, an integer combination of permutation matrices of the gate's spins. $K$ is skew, so $U$ is orthogonal. Each $P_l$ commutes with global rotations, so $U$ does too. The program checks that $K$ is skew and conserves the number of up spins, so $U$ is block diagonal by that number.

*Lemma 3 (gate residual).* For a dyadic proposal $X/L$ with $L=2^{50}$, $\|U-X/L\|_F\le\|(dI-K)X-L(dI+K)\|_F/(dL)$.

*Proof.* $U-X/L=(dI-K)^{-1}\big((dI+K)-(dI-K)X/L\big)$. Since $(dI-K)^{\mathsf T}(dI-K)=d^2I+K^{\mathsf T}K\succeq d^2I$, $\|(dI-K)^{-1}\|\le1/d$. ∎

The residual is computed in Python integers block by block. The program checks $|X|<2^{52}$, so $X/L$ is exact in binary64. The layers act at each seam on rows $6s+5,\dots,6s+8$:

1. **Vertical layer.** On every column, a four-spin gate on rows 5 to 8: $V_0$ on even columns, $V_1$ on odd columns. Each has 4 coefficients over 4 permutations, with $d=10^5$.
2. **Eight-spin layer.** Gate A on columns $\{0,1\}$ and gate B on $\{2,3\}$, rows 5 to 8, translated by 4 columns. Each has 680 coefficients, with $d=10^6$.
3. **Seam8.** On columns $\{1,2\}$, rows 5 to 8, translated by 4 columns. It has 680 coefficients, with $d=2^{26}$.

The program checks that the copies of each layer are disjoint and that seam8 lies inside A ∪ B. Rows $6s+3$ and $6s+4$ are never gated.

The vertical gates on columns $2c$ and $2c+1$ have exactly the support of the A or B copy above them, so the program composes them: $G_A=\mathrm{fl}\big(X_A/L\cdot\mathrm{fl}(X_{V_0}/L\otimes X_{V_1}/L)\big)$, and likewise $G_B$. It bounds $\|U_A(U_{V_0}\otimes U_{V_1})-G_A\|$ in operator norm by $\epsilon_A=e_A+(1+e_A)e_V+\gamma_{256}\|X_A/L\|_F\|\mathrm{fl}(X_{V_0}/L\otimes X_{V_1}/L)\|_F$, where $e_V=e_0+(1+e_0)e_1+u\|X_{V_0}/L\|_F\|X_{V_1}/L\|_F$, the $e$'s are Lemma 3 bounds, and $\gamma_r$ is defined in §7. On this data $\epsilon_A,\epsilon_B\le7.4\cdot10^{-12}$, almost all from the float composition, and $\epsilon_{\rm seam8}\le3.0\cdot10^{-14}$.

**The trial state.** Let $\omega_0$ be the product over $s\in\mathbb Z$ of copies of the strip state of §3, strip $s$ on rows $6s+1,\dots,6s+6$. Each layer is a product of disjoint local orthogonal gates, so conjugation by it is an automorphism of the quasi-local algebra; on a local observable it acts through the finitely many gates that meet its support. Set $\omega(O)=\omega_0\big(\mathcal L_1(\mathcal L_2(\mathcal L_3(O)))\big)$, where $\mathcal L_k(O)=U_k^{\mathsf T}OU_k$ for layer $k$, so layer 1 acts first on the state. $\omega$ is invariant under translation by 4 columns (the strip has period 2 columns and the layers period 4) and by 6 rows, so its cell is the 24-spin cell of §2. It is invariant under global rotations, because $\omega_0$ is and every gate commutes with them.

## 5. The energy of one bond

The trial state is exactly rotation invariant (§3, §4), so $\langle\mathbf S_i\cdot\mathbf S_j\rangle=\tfrac34\langle Z_iZ_j\rangle$ holds exactly in it. The program evaluates $\langle Z_iZ_j\rangle$ for each of the 60 bonds, translating the bond so that its gates sit at their base positions. The backward light cone of $Z_iZ_j$ decides one of four classes:

- **No gate** (rows 3 and 4 of a strip). The two-spin strip density is paired with $Z\otimes Z$.
- **One column-pair group $G$** (two vertical gates and A or B). The input is a product of four-spin densities of the two strips. If the bond's other spin is ungated, a strip density with a signed trace over that spin replaces one factor (below). The input is paired with $G^{\mathsf T}Z_{\rm in}G$, where $Z_{\rm in}$ is $Z$ on the bond spins inside the gate.
- **A and B, no seam8.** The output density on the two bond spins is contracted from the gates' partial maps $P_{(r,r'),i,j}=\sum_tw_tG_{(r,t),i}G_{(r',t),j}$, with $w_t=1$, and the two eight-spin strip densities. The contraction goes strip by strip, so no sixteen-spin matrix is formed.
- **Seam8.** The same contraction gives the eight-spin output density of A and B on seam8's support, which is paired with $E^{\mathsf T}Z_{\rm in}E$.
  - A bond spin in A or B but outside seam8 is handled by $w_t=\pm1$, a $Z$ on that output of A or B.
  - An ungated bond spin (rows 4 or 9) is handled by a signed strip density.
  - The program checks that every partner spin outside the gates lies in an ungated row, and that no bond meets two seam8 copies.

A **signed density** is $\operatorname{Tr}_x[(I\otimes Z_x)\rho_{S\cup\{x\}}]$ for an ungated spin $x$. Pinching shows that it is a trace-norm contraction for every Hermitian input: $\|X_{00}-X_{11}\|_1\le\|X_{00}\|_1+\|X_{11}\|_1\le\|X\|_1$.

**Per-bond radius.** Let $\tilde\rho_T,\tilde\rho_B$ be the computed strip inputs, with $\|\tilde\rho-\rho\|_1\le\delta$ (§6). Let $e_c=\prod(1+\epsilon_G)-1$ over the gate groups in the cone, and let $\mathcal A$ be the float-contraction bound (§7). Then

$$|\langle Z_iZ_j\rangle-v|\le\delta_b+(1+\delta_b)(2e_c+e_c^2)+\mathcal A,\qquad\delta_b=(1+\delta_T)(1+\delta_B)-1 .$$

*Proof.*
- **Inputs.** $\|\rho_T\otimes\rho_B-\tilde\rho_T\otimes\tilde\rho_B\|_1\le\delta_T+(1+\delta_T)\delta_B$, because $\|\rho\|_1=1$. The exact gates, partial traces and signed traces are trace-norm contractions, and the observable has norm 1.
- **Gates.** $\|U^{\mathsf T}ZU-G^{\mathsf T}ZG\|\le2e_c+e_c^2$, and the computed input has trace norm at most $1+\delta_b$. ∎

Then $D^\pm=\frac1{24}\sum_{\rm dimers}\tfrac34(v\pm r)$ and likewise $S^\pm$, summed exactly as fractions, where $r$ is the bond radius plus $2^{-800}$ (§7). No bond is split into Pauli words, so the radius carries no word-count factor.

## 6. Strip marginals and their error $\delta$

**What is computed.** Take a support $S$ with chain span $[a,b]$, so $L=b-a+1$, plus an optional signed site $x$ (counted in the span). The program computes the entries $\rho[K,W]$ of the reduced density, or of the signed density, as follows.
- A left environment starts at the identity at cut $a$.
- A right environment starts, in magnetic sector $q$, at the block-diagonal integer matrix with blocks $\lfloor D_{b+1,j}/(j+1)\rfloor$ for $j\ge|q|$. This is the register density $\bigoplus_jr_j\otimes I_{j+1}/(j+1)$ of §3 at scale $Q$, before normalization by $T_{b+1}$.
- Both are propagated in magnetic blocks with integer arithmetic at scale $Q$. A traced site sums the two slice pairs, with signs $\pm1$ at $x$. A retained site propagates the matrix unit $|t\rangle\langle w|$ for each $(t,w)$, including the charged ones $t\ne w$.
- The halves meet in one exact integer inner product, which is then rounded down.
- Entries with nonzero total charge are zero in every marginal below, by covariance, and are set to zero.

**Reference object.** $\hat\rho$ is the same marginal with every site map replaced by the polar isometry $W_i$ of Lemma 1, started from $R_{b+1}$.

*Lemma 4 ($L\Delta$).* $\|\rho_{[a,b]}-\hat\rho_{[a,b]}\|_1\le L\Delta$, with $\Delta=\epsilon(2+\epsilon)+p(1+\gamma)+p+\gamma$. The same bound holds for signed densities.

*Proof.* Write $\Phi_i(X)-W_iXW_i^{\mathsf T}=(V_iXV_i^{\mathsf T}-W_iXW_i^{\mathsf T})-pV_iXV_i^{\mathsf T}+\operatorname{tr}(E_iX)\sigma_i$, where $\sigma_i$ is a state. For a state $X$ (with spectator spins), the three terms have trace norm at most $\epsilon(2+\epsilon)$, $p(1+\gamma)$ and $\lambda_{\max}(E_i)\le p+\gamma$. Telescope through the $L$ sites: every intermediate is a state, and every $\Phi_i$ and $X\mapsto W_iXW_i^{\mathsf T}$ is a trace-norm contraction. The final register trace and the signed trace are contractions too. ∎

*Lemma 5 (one transfer step).* Measure left environments in operator norm and right environments in trace norm, and suppose the input norm is at most $1.00001$. Let $D$ be the largest full dimension of a cut, $m$ the largest total multiplicity (which bounds every fixed-magnetic dimension), $s=\lceil\sqrt m\rceil$, $\sigma_1=(\epsilon Q+2.01m)/Q$, $\sigma=1.415\,\sigma_1$, and

$$c_{\rm step}=6.01\cdot2Ds+2\sigma Q(1+10^{-5}).$$

Then one computed step differs from the exact $W$-step applied to the same input by at most $c_{\rm step}/Q$.

*Proof.*
1. **Exact steps are contractions.** For a closed site, $X\mapsto\sum_sc_sW_s^{\mathsf T}XW_s$ with $|c_s|\le1$ equals $\mathcal W^{\mathsf T}(C\otimes X)\mathcal W$ for the isometry $\mathcal W=[W_0;W_1]$ and $C=\mathrm{diag}(c_0,c_1)$, so its operator norm is at most $\|X\|$. For a retained unit, $X\mapsto W_t^{\mathsf T}XW_w$, and $\|W_s\|\le1$. The right steps are the adjoint forms, which contract the trace norm. The charge of the pattern plays no role.
2. **Element error.** A computed magnetic entry is $\lfloor A_{jk}\,\lfloor Qc\rfloor/Q\rfloor$, with $\lfloor Qc\rfloor$ from an integer square root. By the Gram check, every stored entry has modulus at most $\sqrt{1+\gamma}$, and $0\le Qc-\lfloor Qc\rfloor<1$. So each computed magnetic entry is within $(\sqrt{1+\gamma}+1)/Q<2.01/Q$ of the exact magnetic entry $c\,A_{jk}/Q$ of $V_i$: the first term from truncating $c$, the second from the outer floor.
3. **Slice error.** At fixed emitted spin, the magnetic sectors map injectively, so the slice is block diagonal up to a permutation. Its error therefore has operator norm at most $2.01m/Q$. With Lemma 1, the computed slice $M_s$ satisfies $\|M_s-W_s\|\le\sigma_1$, and the stacked pair has $\|[M_0;M_1]-[W_0;W_1]\|\le\sqrt2\,\sigma_1$.
   - For a closed step, replacing the slices costs $\sqrt2\sigma_1(2+\sqrt2\sigma_1)$ times the input norm. That is at most $2\sigma$, because $1.415>\sqrt2$ leaves room for the square term. At input norm at most $1.00001$ the cost is at most $2\sigma(1+10^{-5})$.
   - For a retained unit, $(M_t-W_t)^{\mathsf T}XM_w+W_t^{\mathsf T}X(M_w-W_w)$ costs at most $\sigma_1(2+\sigma_1)\|X\|$, which is smaller.
4. **Product rounding.** Each integer product (`kmul`) is within 3 units per entry, that is $3/Q$ (§8). A $d\times e$ block of such errors has trace norm at most $3\sqrt{de\min(d,e)}/Q\le3s(d+e)/(2Q)$, which also bounds its operator norm. For a fixed choice of $(t,w)$ or $s$, each magnetic label occurs at most once on each side, because the labels of one product differ by a fixed charge. So the blocks form a direct sum, and summing over them gives at most $3sD/Q$ per product. This holds for charged units as well as neutral ones.

   A step has two products per choice; the first product's error passes through a factor of norm at most $1+10^{-9}$. A closed step has two choices. Together that is at most $6.01\cdot2Ds/Q$, and a retained step costs half of it. ∎

*Lemma 6 (entries).* With $l=(10^4+Ds+L\,c_{\rm step})/Q$ and the program's check $1+l<1.00001$, every computed entry, read as a real number, is within $\eta=l(1+l)+1/Q$ of the corresponding entry of $\hat\rho$.

*Proof.*
1. **Start.** The left start is exact. The right start differs from $R_{b+1}$ by at most $|T-Q|/Q\le10^4/Q$ (normalization) plus the floors. A floor block of size $m_q$ has trace norm below $m_q\sqrt{m_q}/Q$, and summing over the magnetic sectors gives at most $sD/Q$.
2. **Induction.** Each step adds at most $c_{\rm step}/Q$ to the error (Lemma 5). The exact steps do not enlarge an earlier error (Lemma 5, part 1), and the norms stay below $1+l$.
3. **Join.** The two halves have errors $l_L$ and $l_R$ with $l_L+l_R\le l$. The join satisfies $|\langle\tilde X,\tilde Y\rangle-\langle X,Y\rangle|\le l_L(1+l_R)+l_R\le l(1+l)$, by $|\langle X,Y\rangle|\le\|X\|\|Y\|_1$. The final floor adds $1/Q$. ∎

**Filled entries.** Every plain marginal here, $\rho$ and the reference $\hat\rho$ alike, is real, symmetric and rotation invariant. A signed density is real and symmetric and commutes with total $S_z$, since $Z_x$ is real, diagonal and commutes with $S_z$; the global flip $u^{\otimes}$ maps $Z_x$ to $-Z_x$. So two identities hold exactly:
- $\rho[K,W]=\rho[W,K]$;
- with $\bar K$ the complement and $u=e^{-i\pi S_y}$ per site, $\rho[\bar K,\bar W]=(-1)^{|K|+|W|+n_Z}\rho[K,W]$. Here $|K|$ counts down spins and $n_Z$ counts signed sites.

The program computes one entry per orbit of these symmetries and fills the rest. It also extends right environments of two-plaquette supports by the flip $W|j,q\rangle=(-1)^{(j-q)/2}|j,-q\rangle$. This is exact for the reference object. The polar blocks have the same Clebsch-Gordan form as the stored ones (Lemma 1), so by the third coefficient identity of §3 the slices satisfy $W_{1-s}=(-1)^s\,F\,W_s\,F^{\mathsf T}$ blockwise, with $F$ the flip on the cut labels. Both starts are the same in sectors $q$ and $-q$, and the flip leaves them unchanged, since they are block diagonal in $j$. A filled entry or flipped environment equals its source up to a sign or a signed permutation, and the reference object obeys the same relation exactly, so it has the same error.

*Coverage.* Every zero-charge entry is written, either by an exact join or by a fill from a written partner. A joined value sums all magnetic sectors present in both halves. A sector missing from either half has no admissible path, so its contribution is exactly zero in the computed entry and in the reference object alike. A written value can therefore be zero. Each half-stack holds one pattern of each transposed pair; for two-plaquette supports the left stack is further reduced to one pattern per orbit of {transpose, flip}. Given a target pattern $(l',r')$, pick the symmetry $h$ with $hl'$ in the left stack. The right stack, its transposes and (for two-plaquette supports) its flips contain $hr'$. So the program computes $(hl',hr')$, and the fill applies $h^{-1}$ to both halves at once. The program also checks coverage at run time. For each returned density it records which entries were written, whether computed or filled. It stops unless every zero-charge entry was written and every other entry is exactly zero. If some zero-charge entry had no admissible sector in any representative, it would stay unwritten and the run would stop. So the coverage argument above explains the check; soundness rests on the check.

*Theorem ($\delta$).* For an $n$-spin density or signed density with span $L$,

$$\|\tilde\rho-\rho\|_1\le\delta(n,L)=2^{\lceil n/2\rceil}\big(\lfloor\sqrt{\tbinom{2n}{n}}\rfloor+1\big)\big(\eta(L)+2^{-52}\big)+L\Delta .$$

*Proof.* $\hat\rho$ has the same symmetries as $\rho$, because the $W_i$ are real covariant isometries and $R_{b+1}$ is invariant. So its nonzero-charge entries vanish, and it obeys the transpose and flip identities exactly. At most $\binom{2n}{n}$ entries have zero charge. Their errors against $\hat\rho$ are at most $\eta$, plus $2^{-52}$ for returning each entry in binary64, since computed entries are below 2 in absolute value. So the Frobenius error is at most $\sqrt{\binom{2n}{n}}(\eta+2^{-52})$. Trace norm is at most $\sqrt{2^n}$ times Frobenius norm. Add Lemma 4. ∎

For orientation, at the program's limit $\gamma=4096/Q$ with $D=744$ and $m=226$: $\delta(8,16)=4.2\cdot10^{-9}$ and $\delta(8,19)\approx4.9\cdot10^{-9}$, the largest support used.

## 7. Float roundoff in the energy contraction

For a binary64 product whose entries are dot products of length $r$ (any order, fused multiply-add allowed), $|\mathrm{fl}(AB)-AB|\le\gamma_r|A||B|$ entrywise, with $\gamma_r=ru/(1-ru)$ and $u=2^{-53}$ (Higham, *Accuracy and Stability of Numerical Algorithms*, (3.13)). By Cauchy-Schwarz, the Frobenius error is at most $\gamma_r\|A\|_F\|B\|_F$. The program chains this through every product with the computed norms (`mm`):
- the partial maps $P$ (length $2^{\#\rm traced}$);
- the contractions with the two strip densities (length 256 each);
- the contraction with the other partial map (length $2^{16}$);
- the observable $G^{\mathsf T}\mathrm{diag}(z)G$;
- the final pairing.

Kronecker products cost one rounding per entry. Reshapes, transposes, sign flips and power-of-two scalings are exact. Gradual underflow adds at most $2^{-1075}$ per product term, which is covered by $2^{-900}$ per product and $2^{-800}$ per bond.

A computed Frobenius norm is turned into a bound as $(\mathrm{fl}\|x\|_F+2^{-480})(1+2^{-20})$, valid for at most $2^{32}$ entries. The program pins BLAS to one thread.

## 8. Integer arithmetic

`kmul` checks that each factor is at most $1.0625Q$ in absolute value and that the inner length is at most 320. It splits each factor into digits $a=a_0+2^{20}a_1+2^{40}a_2$ with $0\le a_0,a_1<2^{20}$ and $|a_2|\le1114112$. Each digit product sum is at most $3\cdot320\cdot1114112^2<1.2\cdot10^{15}<2^{53}$, so the binary64 dot products are exact integers in any summation order. The result keeps $t_4\cdot2^{20}+t_3$ and floors $t_2/2^{20}$, $t_1/2^{40}$ and $t_0/2^{60}$. It lies in $(ab/Q-3,\,ab/Q]$, so it is within 3 units of the exact product. A check $|t_4|\le2^{41}$ rules out int64 overflow.

`kjoin` computes $\lfloor\sum ab^{\mathsf T}/Q\rfloor$ exactly. It checks the same input range and splits into four 15-bit limbs, the top one signed with modulus at most 34816. It forms limb products in chunks of 8192, each sum at most $8192\cdot34816^2<10^{13}<2^{53}$, so each chunk is exact. It accumulates in int64 over a checked total inner length of at most 400,000, below $400000\cdot34816^2<4.9\cdot10^{14}$. It recombines the limbs in Python integers and applies one floor.

## 9. What the program checks

1. The structure of the decoded data. Soundness does not depend on the data matching any archived file, because every property used is checked on the decoded data.
2. For each reduced stack: the Gram bound $\gamma\le4096/Q$; $2\epsilon-\epsilon^2\ge\gamma$; $p\ge\gamma$; the limb ranges and inner lengths of `kmul` and `kjoin`.
3. $|T_i-Q|\le10^4$, and the integer positivity certificates for $R_i$ and $Y_i$ at every cut.
4. For each density:
   - $1+l(L)<1.00001$;
   - $\delta(n,L)$ evaluated exactly from the checked $\gamma$, $D$ and $m$;
   - coverage: every zero-charge entry written, every other entry exactly zero.
5. For each gate: integer data, skew symmetry, conservation of the up-spin count, $|X|<2^{52}$, and the residual of Lemma 3.
6. The layout and the light cones: disjoint copies; seam8 inside A ∪ B; at most one seam8 copy per bond; exactly an A and a B when two groups meet a bond; ungated partner spins; 60 bonds.
7. $S^+<0$ and $D^++b\,S^+<-3/8$ in exact rationals. The interval is printed only if both hold.
