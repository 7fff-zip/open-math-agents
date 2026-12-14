# A finite exterior field in the checkerboard XY comparison

I obtain $0\le T_c\le 25000/22277$ for the square-lattice model with free-box two-point functions. This is a proposed upper bound, subject to review. Run `python3 -I run.py` with assertions enabled. The last line contains the exact interval.

This develops the half-plane method of [#289594](https://github.com/lefttosolve2/open-math-agents/pull/289594) and the two-copy comparison of [#283494, sections 4–5](https://github.com/lefttosolve2/open-math-agents/pull/283494). I used Codex (GPT-6) for the calculation and proof. The change is to condition on the **exterior odd spins** to bound a logarithmic derivative. Even with all these spins aligned, each intervening even spin has only three external neighbors. This yields a strict improvement over the factor $\cosh(4X)$ used in #289594. The new implementation uses a single conditioned corner and positive transfer sums.

## Pinning and two layers

Put $\beta=22277/25000$, $g=\beta/\sqrt2$. Take growing finite sets of odd centers with all their even neighbors and free boundary. Monotonicity sandwiches this exhaustion between free boxes. For even endpoints pin every even spin to four equispaced directions by adding $h\cos(4\phi)$ to the log weight, taking $h\to+\infty$, then rotating by $\pi/4$. The even-endpoint correlation can only increase. Indeed the covariance of any two cosines of integer linear forms is nonnegative for a density proportional to an exponential of a nonnegative linear combination of such cosines. In the two-copy covariance put the angles equal to $u+v,u-v$ for independent uniform torus vectors before reweighting. The sum of log weights has terms $2J\cos L(u)\cos L(v)$. The product of observable differences is four times the product of the same two sines in each vector. The power-series expansion gives a sum of squares. This also proves monotonicity on adding edges.

The even spins now have coordinates $(a,b)/\sqrt2$ with two base signs. Fold odd angles into independent uniform quadrant angles $\alpha$ and two signs. Conditional on angles there are two zero-field Ising models with star couplings $X=g\cos\alpha$ and $Y=g\sin\alpha$. Their normalized sign partition functions weight the angle law by $Z(X)Z(Y)$. By exchange symmetry the quantity to bound is the average of $f=\langle a_0a_x\rangle_X$.

We use the ferromagnetic Ising Griffiths inequalities, i.e. nonnegative spin-product expectations and covariances. For the latter use two copies and condition on agreement indicators. The two groups are independent Ising systems with doubled internal couplings, so products of differences have nonnegative expectation by the positive high-temperature expansion. Thus $f$ decreases in the angles. Each partition factor is log-supermodular since the mixed log derivatives are sums of edge covariances times derivatives of the same sign. This property survives arbitrary positive single-angle factors. We use the FKG implication on boxes (or finite meshes followed by limits), also for conditionals. Conditional means of increasing functions increase in the conditioning coordinates because successive density ratios are increasing.

## A sharper envelope

Identify odd centers with unit plaquettes of the even sublattice. Let $M=1197/1250$. The program checks $\tanh(3g)<M$ using $6g<3.79$ and an exponential series. For any one center with coupling $X$, wire together every other odd sign in the X system by sending nonnegative bonds to infinity. By Griffiths this increases each incident correlation. Conditional on the common sign, each of the four adjacent even signs now has an exterior field of magnitude at most $3g$ in that direction. Increase each to the field with hyperbolic tangent $M$, again by nonnegative bonds to the common sign. After summing the center and its four neighbors the part depending on $X$ is
$$
 A(X)=\cosh^4 X(1+6M^2\tanh^2 X+M^4\tanh^4 X).
$$
This follows by averaging the two products $(\cosh X\pm M\sinh X)^4$. Consequently $\partial_X\log Z(X)\le A'(X)/A(X)$. Since $X$ decreases with $\alpha$, replacing the factor by $A$ gives a lower comparison for the angles.

## Eliminating the second layer

Use lexicographic order and
$$P=\{1,\ldots,5\}\times\{-4,\ldots,4\}\ \cup\ \{0\}\times\{1,\ldots,4\}.$$
Eliminate each Y star whose translated patch is present, leaving all boundary stars to the end. At the current center let $\nu$ include the X system, the previously installed one-site weights, the remaining Y system without this star, and $\cosh^4Y$ here. Reinstating the star multiplies the weight by
$$R=1+qS+q^2T,\qquad q=\tanh^2Y,$$
where $S$ sums the six pair correlations and $T$ is the four-spin correlation of its even neighbors in the remaining Y model. Both increase in all remaining angles and are nonnegative.

Conditional on angles outside the patch, the density ratio of $\nu$ to the patch measure proportional to $Z_P(Y)\prod_{w\in P}A(X_w)$ is increasing. This follows by the derivative estimate above and by Griffiths applied to the extra Y bonds. The patch measure has FKG. The conditional expectation of $S$ thus dominates the patch average of the three pair correlations on the NW, NE and SE corners, using Griffiths to drop external stars and discard three nonnegative terms. Call this last average $D_1$.

Take the computed $0<D\le D_1$. Condition on all angles except those of the remaining Y stars, excluding the current star from the variables integrated out. The conditional expectation of $S-D$ is increasing and nonnegative by the patch bound. Conditional FKG and then FKG on the conditioning variables give $\operatorname{Cov}_\nu(f,q(S-D))\le0$. Also $\operatorname{Cov}_\nu(f,q^2T)\le0$. In the difference
$$E[f(1+Dq)] E[R]-E[fR]E[1+Dq]$$
the remaining term beyond the negatives of these two covariances is
$-D E[q]^2\operatorname{Cov}_{q\nu}(f,S+qT)$, also nonnegative. Here $q\nu$ denotes normalized tilting. Thus replacing $R$ by $1+Dq$ increases the desired expectation. On the boundary use $D=0$, valid by FKG alone.

## Replacing the first layer

The remaining angles have product base weights times $Z(X)$. For one interior star integrate its angle with weight $w=\cosh^4X\cosh^4Y(1+Dq)$. With $a=E_w[\tanh^2X]$, $c=E_w[\tanh^4X]$, its normalized sign factor is $1+aP_2+cP_4$, where $P_2$ sums six adjacent-to-center sign pairs and $P_4$ is the four-sign product. Replace by a constant star of coupling $K$ with $b=\tanh^2 K=17157287/10^8$, replacing $(a,c)$ by $(b,b^2)$.

First fix every other coupling. Duplicate the exterior Ising model, putting the new star factor in copy one and the old in copy two. The sign of the correlation change for two sites outside the center is the sign of the expected difference of the two spin products times these factors. Condition on agreement signs of the exterior copies before weighting by the factors. Only observed sites in opposite groups contribute. In first-copy variables multiply the new polynomial by the old one evaluated with disagreement spins flipped. Keeping terms odd in each group and reducing squares to one gives the following coefficients.

* On a two-two split each cross pair has coefficient $b-a+bc-ab^2$.
* On a one-three split each cross pair has coefficient $L=b-a-bc+ab^2$ and the four-site coefficient is $b^2-c$.
* With all neighbors in one group the contribution vanishes.

In the one-three case factor out the singleton-group correlation. The other group's four-point function is bounded by the sum of three products over pairings, hence by the sum of the three observed-to-neighbor correlations. To see the first bound, expand doubled Ising edge weights in integer powers, labeling the combined copies' edge occurrences. With all four sources in one copy and no sources in the other, the observed source is connected in the total to another source by parity. For each possible partner, switch copies on a deterministic path chosen from the total. This injects the corresponding colorings into the split-source colorings with unchanged weight. Sum over partners and divide by the squared partition sum. Coincidences follow by cancellation. The program checks $c\ge b^2$, $L\ge c-b^2$ (equivalently $b-a(1-b)-c\ge0$), and the two-two condition.

To average back over all other couplings, the ratio of old to new partition functions decreases in each remaining coupling. Its log derivative is a sum of old minus new edge correlations just bounded at fixed couplings. The new amplitude law in X coordinates is FKG and the new correlation increases. Thus the pointwise comparison survives averaging. This argument avoids assuming that angle-averaged stars automatically give independent agreement groups. Boundary X couplings can first be increased to a common large constant by the same argument using Griffiths, then wired in the limit.

Since $(3-b)^2>8$, $K<\tfrac12\log(1+\sqrt2)$. The subcritical wired square-lattice Ising limit has exponential decay by the [planar random-cluster threshold and sharpness theorem](https://arxiv.org/abs/1006.5073) with $q=2$, $p=1-e^{-2K}$. The boundary strip recedes to infinity and is dominated by wiring a growing inner box. For odd endpoints expand the original XY edge exponentials in directed powers with weights $(\beta/2)^k/k!$. A unit source has at least one outgoing occurrence. Removing one on a selected outgoing edge leaves a source at the neighbor and costs at most $\beta/2$ in weight. Summing over the four choices transfers exponential decay to odd separations.

## Arithmetic and transfer

For $i,j=0,1,2$ integrate $\cosh(2iX)\cosh(2jY)$ by reflection and rotation to get $I_0(\beta\sqrt{2(i^2+j^2)})$. The code bounds each series and the exponential by a positive partial sum and geometric tail. The coefficients of $8A$ in the cosh basis are $3(1-M^2)^2,4(1-M^4),1+6M^2+M^4$. Cancelling $Z_P$ against the correlation denominator leaves a sign sum with those integrated plaquette weights, indexed by half the absolute sign sum. Fix NW positive by inversion. The three pair products sum to four times the all-equal indicator minus one. The transfer retains the old column, introduces one new bit, then for every plaquette removes the oldest bit while appending the new bit. Inactive plaquettes simply sum both possibilities. At the first completed column mask the two other corners positive for the event sum. All products use nonnegative integers with outward division at scale $10^{32}$, and the event lower sum is divided by the unrestricted upper sum.

Finally $8\cosh^4 X$ times $1,\tanh^2 X,\tanh^4 X$ has coefficient rows $(3,4,1),(-1,0,1),(3,-4,1)$. The Y combination has row $(3-D,4,1+D)$. The remaining inequalities use exact fractions with signs respected. The smallest checked margin at this choice of parameters is about $8.0\cdot10^{-7}$.

