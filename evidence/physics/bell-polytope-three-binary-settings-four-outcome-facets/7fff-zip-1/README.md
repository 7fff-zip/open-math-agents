# Complete Bell facet classification opposite three binary Bob settings

The $(3,3,4,2)$ polytope has **159 classes**, **23,973,264 labelled facets** and **2,877,374,232 ridges**. There is one positivity class. The enumeration also gives a general result. With Bob fixed, every other facet comes from one of **41** patterns by duplicating outcomes and adding unused Alice settings. The patterns have at most five settings, with at most four distinct outcomes at any one setting. We never exchange parties.

The 159 and the labelled count agree with [Jesus and Zambrini Cruzeiro](https://arxiv.org/abs/2212.03212). [Staufenbiel](https://arxiv.org/abs/2604.22859) studied these classes by sampling. The five-setting bound also follows from [Zambrini Cruzeiro and Gisin](https://arxiv.org/abs/2611.37893). See [#231823 by @zainhash](https://github.com/lefttosolve2/open-math-agents/pull/231823) for the earlier exact count and ridge result and [#285438 by @xor2k](https://github.com/lefttosolve2/open-math-agents/pull/285438) for a second count. I use their interpolation viewpoint and the rank deficit idea from #231823. This program generates its own certificates. Its main additional steps are the reduction to positive circuits, an enumeration independent of both Alice parameters, and a count by stabilizers for arbitrary multiplicities.

## Reading the certificate

Run `python3 -I run.py` without optimization. The last line gives the claimed integer interval. The following switches expose data constructed during the same verification.

* `--cores` emits the 41 patterns with integer inequalities.
* `--facets` gives all 159 integer normals, masks and tight vertices, in order starting at index zero.
* `--neighbors 1` emits the entire ridge map for the second representative. Each record maps to the class `target`. Take the Cartesian product of the three lists in `settings` for the adjacent labelled facets in that record. Change the index to any integer from 0 through 158.
* `--count 5 4` gives the class and labelled counts for five Alice settings and four outcomes. Both arguments can vary, with $X\ge1$ and $A\ge2$.

For example, the counts including positivity are

| Alice settings | $A=2$ | $A=3$ | $A=4$ | $A=5$ |
|---|---:|---:|---:|---:|
| 2 | 2 | 5 | 10 | 22 |
| 3 | 3 | 25 | 159 | 754 |
| 4 | 6 | 80 | 766 | 5,088 |
| at least 5 | 7 | 115 | 1,262 | 9,792 |

With $X=3,A=2$ the count keeps Alice and Bob distinguished. For $X=3,A=4$ the tight vertex index is $8(16f_0+4f_1+f_2)+i$ with zero-based Alice outcomes $f_x$ and Bob's three answers the bits of $i$, low bit first.

## Coordinates and contact sets

Write $b_i=(1,i_0,i_1,i_2)$ using the bits of $i$. Use homogeneous coordinates consisting of $b_i$ followed by $[f_x=a]b_i$ for each Alice setting and each outcome except its last. The order is setting, then outcome, then coordinate. The printed inequalities have nonnegative slack. These functions are linearly independent on the product of deterministic strategies. This follows by fixing Bob, varying one Alice answer at a time and using that the $b_i$ span four dimensions. Conversely every joint probability is recovered by subtraction. For the requested scenario the homogeneous rank is 40.

A linear form on these coordinates is a sum $\sum_x P_{x,f_x}(i)$ of affine functions on the cube. Its only redundancy is to add an affine function common to all outcomes of each setting, with the added functions summing to zero. This follows again by varying a single answer. A nonzero nonnegative slack is a facet exactly when the space of forms vanishing on the tight vertices is one-dimensional.

Write $h_x(i)=\min_a P_{xa}(i)$. Let $S$ consist of the sites where $\sum_x h_x=0$. At each such site the tight Alice strategies form the Cartesian product of the minimizing outcomes. The masks in the program encode $T_{xa}=\{i\in S:P_{xa}(i)=h_x(i)\}$, with bit $i$ representing site $i$. The tight vertices and these masks determine each other.

If one $T_{xa}$ fails to span in homogeneous coordinates, an affine function $L\ne0$ vanishing on it gives an annihilator $[f_x=a]L(i)$. For a facet this is proportional to the slack, so choose the sign making $L$ nonnegative on the cube. Write $L$ as its minimum plus nonnegative multiples of bits and complementary bits by choosing the literal according to each coefficient's sign. Even a constant splits into opposite literals. Each nonzero summand times $[f_x=a]$ must be proportional to the slack. Thus only joint positivity is possible. Conversely the annihilator of the tight vertices of a positivity inequality has this form, since all choices avoiding the specified Alice answer are tight. The remaining $L$ must vanish on a square so has one freedom. This accounts for $6XA$ facets.

We can now suppose all outcome masks span. Choose a basis of four sites in $S$. Subtract the interpolant of each height on this basis from all its setting's planes. The interpolants sum to zero. Each normalized height has $d=|S|-4$ coordinates. For each mask choose a basis $B$ contained in it. The entire plane is its interpolant $I_Bh_x$. Let $U_x$ be the space of normalized heights for which those interpolants equal the heights on the corresponding masks.

The annihilator is the kernel of addition on $\bigoplus_x U_x$. Indeed every vanishing form has common values at each site's allowed outcomes by varying one answer, and these values sum to zero. Normalization removes exactly the redundancy. Conversely the interpolants reconstruct the form uniquely and it vanishes on all tight vertices. A zero normalized height forces all its planes to be zero, all masks to equal $S$ and $U_x=0$. Delete these unused settings. Duplicate masks within a setting force equal planes and impose the same equations. Collapse them to one. Either operation is reversible with no change in the kernel or off-site minimum. The remaining pattern is called a core. At least two settings remain and $1\le d\le4$.

## Generating all cores by positive circuits

For each retained setting consider the cone in normalized height space given by the equations defining $U_x$ and $I_B h(i)\ge h(i)$ on all of $S$ for every selected plane. It contains $h_x$. It is pointed, since any vector in both the cone and its negative agrees with one affine interpolant everywhere and is zero after normalization. A pointed polyhedral cone is generated by its extreme rays, for instance by slicing with the sum of its nonnegative constraint slacks equal to one and taking vertices. This slice is bounded since a recession direction would belong to the lineality space.

Each extreme ray has $d-1$ independent active equations. Otherwise one could perturb along a second independent direction in the common nullspace, preserving every strict inequality in both signs. The active equations are all interpolation equalities of upper supporting planes. `Case.rays` takes every basis in $S$, collects all possible equality rows, tries all subsets of size $d-1$ and both orientations, and checks rank using actual upper contacts. Extra rays do no harm. On the full cube this leaves just 22 directions.

Represent each $h_x$ by a positive combination of independent extreme rays of its cone. Such a representation follows by reducing a dependence until at least one coefficient vanishes. Concatenating the chosen columns across settings gives a positive dependence since the heights sum to zero. Every dependence of these columns gives an element of the addition kernel by adding within each setting, injectively by independence in each block. Hence the dependence space is exactly one-dimensional. There can be no repeated ray, as it would give a mixed-sign dependence. The chosen columns form a **positive circuit** of size at most $d+1$.

The program tries every subset of 2 through $d+1$ ray directions and keeps those with one-dimensional relation space and a strictly positive generator. Subsets $S$ are reduced by the 48 cube symmetries. Within a fixed $S$ we reduce circuits by its stabilizer, moving the sites and subtracting the new basis interpolant. This is invertible modulo affine functions and preserves positive circuits with corresponding rescalings. On the full cube there are 15 circuit orbits.

For each circuit, try every set partition into two or more blocks and sum the weighted rays within each block. For the resulting heights try **all** sets of distinct upper supporting planes through four independent sites whose contacts cover $S$. A single plane would force the height to vanish. Retain exactly those with positive sum of row minima off $S$ and actual addition kernel dimension one. In particular there is no assumption that the cones are simplicial. Twice all interpolation coefficients are integers by Cramer's rule, checked on every basis. The program finds one core with seven sites, 40 with eight, and none on smaller sets. For all 41, `verify_core` also constructs an integer normal in the full coordinates of the core and tests every deterministic vertex and the rank of the tight ones.

## Counting the lifts

Sort masks within each row and rows within the pattern, then minimize over the 48 cube actions. This implements exactly the specified group because masks determine the tight set. Unused rows and duplicate masks are intrinsically recognizable, so lifts of inequivalent cores cannot coincide.

Let $H$ be the subgroup of the cube acting on a core by permuting its rows and the distinct masks within them. Distinct active rows cannot have identical sets of masks. In fact their $U_x$ would be identical and nonzero, giving a kernel element supported on just these two rows with opposite heights. Facetness then forces just two rows with opposite heights. Identical contacts imply both signs admit the same supporting planes, so all interpolants agree with the heights everywhere, forcing zero.

For $s$ active settings, each with $k_x$ distinct masks, there are
$$
\frac{48}{|H|}\frac{X!}{(X-s)!}\prod_x\sum_{j=0}^{k_x}(-1)^{k_x-j}{k_x\choose j}j^A
$$
labelled lifts if $X\ge s$. This chooses an oriented core, injects its rows into settings and maps outcomes onto masks. For classes, assign positive multiplicities summing to $A$ within each row and quotient by $H$. For one group element and a cycle of rows of length $t$, assign multiplicities in the first row fixed by the $t$th power. If this permutes masks in cycles of lengths $l$, the count is the coefficient of $z^A$ in $\prod_l z^l/(1-z^l)$. Multiply over row cycles and average over $H$. This is `statistics`. For the requested case `expanded` separately constructs every multiplicity pattern and reduces it directly by the group.

## Ridge map and arithmetic

`certify` obtains one primitive integer inequality per class, tests all 512 vertices, and verifies homogeneous tight rank 39. For the ridge graph we pair each representative with every labelled facet, pruning before the outcome permutations are fully expanded. The second facet's class is recorded at generation. The program checks that no two classes generate the same oriented rows and that the labelled total agrees with the counting formula.

Intersect corresponding outcome masks. Restrict them to the sites $S'$ still covered in every row. If these sites have rank below four the common rank is at most 30. Otherwise let $r_{xa}$ be each restricted mask's homogeneous rank. Its plane, with common heights fixed, now has $4-r_{xa}$ free coefficients. Affine dependencies on the mask give exactly the equations for these heights to be interpolable. Normalize on a basis in $S'$ and substitute $h_2=-h_0-h_1$. With $t$ the rank of the resulting equations, the dimension of the common annihilator is
$$
2(|S'|-4)-t+\sum_{x,a}(4-r_{xa}).
$$
A ridge is exactly dimension two in this formula. Cube dependencies are represented by their entries at sites $3,5,6,7$, since the other four form a basis. For dependence spaces $P,Q,R$ the block equations have rows $(P,0),(0,Q),(R,R)$. If $P,Q$ intersect trivially all three ranks add. Otherwise `meet_rank` performs the full elimination.

Before restricting to $S'$, the sum of rank deficits already gives a lower bound. `candidates` uses an inverted index of row types and bit sets to discard only totals exceeding two. Within each setting all permutations producing the same sorted intersections have the same rank test. Their full lists are kept for counting and for the optional adjacency output. The code checks reciprocity of the labelled incidences between each pair of orbits and divides their sum by two.

All ranks, tests, coefficients and counts use unbounded integers. Elimination uses cross multiplication and removal of common divisors. No floating-point geometric decision, random sampling, external file or network query is involved. The prior labelled and ridge totals are regression checks only.
