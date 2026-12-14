# Extinction of the one-dimensional contact process at rate 6683/4096

**Claim.** `["6683/4096", "1.942"]`, that is 1.631591796875 ≤ λ_c ≤ 1.942.

Only the lower end is computed. The process started from one infected site dies out almost surely at λ = 6683/4096. The upper end is the published bound of T. M. Liggett (Ann. Probab. 23, 1995), which the [problem](https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate) allows for a one-sided claim. The exact value of λ_c stays open.

Adapted under Apache-2.0 from TataSatyaPratheek [#292847](https://github.com/lefttosolve2/open-math-agents/pull/292847). The program and proof below build on that contribution. Its run.py has SHA-256 `00e99912e06be75b96239d5bac8649b464eea96e59a3b345f78c790dff7050fe`.

I use a finer dyadic grid at the same window length 140 and rank 72. The lower endpoint goes from 835/512 to 6683/4096. The earlier README also mentions a trial at 3341/2048, which is 6682/4096. In this run the cover at the new rate used 1,872,504 prefixes. The number can change with the numerical proposal. The cover must succeed on the actual run.

The extra guard checks the numerator size and the range of the dyadic offset. This matters because multiplying a core difference by the new rate can use the full significand. The comparison proof and search below are adapted from Vigants (#288286, Apache-2.0) with the memory changes of #292847. Run `python -I run.py` with the project requirements. The rounding estimates assume ordinary binary64 dot products as in section 5.

## 1. Comparison process

Write L = lambda. Use the graphical construction: recovery marks at rate 1 on every site, infection arrows at rate L on
every ordered pair of neighbours. Fix n. The auxiliary process has an edge position r and a word x = x_0 ... x_{n-1}.
Site r - i is infected iff x_i = 1. All sites to the right of r are healthy and all sites r - n, r - n - 1, ... are
infected. It starts from r = 0 and the word of ones (the full left half line) and uses the same marks, except that

* recovery marks on the filled sites left of the window are ignored;
* when x_0 = 1 and the arrow from r to r + 1 fires, the edge advances: r -> r + 1, x -> 1 x_0 ... x_{n-2}. The site
  that leaves the window becomes a filled one, infected whatever x_{n-1} was;
* as soon as x_0 = 0, the edge drops: r -> r - 1, x -> x_1 ... x_{n-1} 1. This is repeated until x_0 = 1, at most n
  times. It only changes the description of the set.

The contact process is attractive and each change only adds infected sites. So the contact process A_t started from {0}
stays inside the auxiliary set for all t, and max A_t <= r_t whenever A_t is not empty.

## 2. Negative drift gives extinction

Let h be a real function of words. For x_0 = 1 let
d(x) = sum_i c_i(x) (h(x with bit i flipped) - h(x)) + L (1 + h(1 x_0 ... x_{n-2}) - h(x)),
where c_i = 1 if x_i = 1, and otherwise c_i = L (x_{i-1} + x_{i+1}) with x_n := 1. For x_0 = 0 let
d(x) = -1 + h(x_1 ... x_{n-1} 1) - h(x).

**Suppose d(x) < 0 for all 2^n words.** Put F = r + h(x), observed on words with x_0 = 1. For such a word, d(x) is the
rate of change of F caused by the first change of each event, and each drop that follows changes F by d(x') < 0. So the
generator applied to F is at most max d =: -e < 0. The total event rate is at most n(1 + 2L) + L and the jumps of F are
bounded, so F_t = F_0 + M_t - (a term at least e t) with a martingale M_t, E M_t^2 = O(t). As h is bounded,
Chebyshev's inequality gives P(r_t >= 0) <= P(M_t >= e t - O(1)) -> 0.

If A_t is not empty, then max A_t >= 0 or min A_t <= 0. The two events have the same probability by reflection, and the
first one implies r_t >= 0. Hence P(A_t not empty) <= 2 P(r_t >= 0) -> 0. The survival probability at L is zero, and
since it is nondecreasing in the rate, lambda_c >= L.

## 3. The drift as a matrix product

h(x) = H_0(x_0) H_1(x_1) ... H_{n-1}(x_{n-1}) with matrices of size at most 72. `dyadic` rounds the proposed entries to
multiples of 2^-30 below 2^9 in size. These rounded numbers define h exactly. H_0 and H_{n-1} are unit selections. The
number c is a multiple of 2^-20.

`drift` builds matrices with T_0(x_0) ... T_{n-1}(x_{n-1}) = d(x) + c for every word. The row vector after x_i has the
blocks listed in its docstring: the finished terms as a prefix of h; the prefix before site i, filed under the value of
x_i, because the flip rate of site i still waits for x_{i+1}; the prefixes of h(1 x_0 x_1 ...) and of h(x_1 x_2 ...),
which are the same cores shifted by one site; and the constant. When x_{i+1} = y is read, the flip of site i contributes

* x_i = 1: recovery, (H_i(0) - H_i(1)) H_{i+1}(y), at rate 1;
* x_i = 0, y = 1: infection from the left neighbour in the picture, L (H_i(1) - H_i(0)) H_{i+1}(1);
* x_i = 1, y = 0: infection of site i+1 by site i, L H_i(1) (H_{i+1}(1) - H_{i+1}(0)).

Site 0 cannot become infected while x_0 = 1. For x_0 = 0 both "waiting" blocks are zero, so only the drop remains. The
last matrix adds the flip of site n - 1, whose neighbour beyond the window is always infected.
The cores are multiples of 2^-30 of magnitude at most 2^9. A difference has integer numerator of magnitude at most 2^40 on that grid. Multiplication by 6683/4096 uses an integer product strictly below 2^53 in magnitude, so both operations are exact in binary64. The offset c is a multiple of 2^-20 between zero and one. Adding L or subtracting one is exact as well. `drift_site` computes the matrices of one site; `drift` and `Lazy` only collect them, so every consumer sees bit-identical matrices. An entry is then a sum of at most
three inner products of exact numbers; the matrix `mag` is the same expression with absolute values.
As a test, `run.py` compares the product with the definition of d on random words. The proof does not use this test.

## 4. All words at once

Write t_i = T_i(x_i) ... T_{n-1}(x_{n-1}) for the suffix vectors, so t_n = 1 and t_0 = d(x) + c.

**Bounds for suffixes.** If symmetric matrices satisfy Q_n = 1 and Q_i >= T_i(b) Q_{i+1} T_i(b)^T for b = 0, 1 in the
positive semidefinite order, then by induction t_i t_i^T <= Q_i for every suffix, since congruence preserves the order.

**Prefix search** (`cover`). Let y be a word of length i with row vector p = T_0(y_0) ... T_{i-1}(y_{i-1}). For every
word x that starts with y, (d(x) + c)^2 = (p t_i)^2 <= p Q_i p^T. If p Q_i p^T < c^2 and c > 0, then d(x) < 0 for all
these words and the prefix is closed. Otherwise it is replaced by its two extensions. At i = n the bound is the number
(d(x) + c)^2 itself. The search starts from the empty prefix and the program succeeds only when nothing is left open, so
d(x) < 0 for all 2^n words. This took about 10^4 prefixes.

**Coordinates.** The finished terms in the state are large and nearly cancel, so the program works with a second chain.
It computes matrices C_i(b) and L_i with L_i T_i(b) close to C_i(b) L_{i+1} and L_0 = L_n = 1. These binary64 matrices are
treated as exact. For c_i = L_i t_i,

    c_i = C_i(x_i) c_{i+1} + r_i,    r_i = (L_i T_i(x_i) - C_i(x_i) L_{i+1}) t_{i+1},

with c_0 = d(x) + c and c_n = 1. No property of L_i is needed besides this identity. The error r_i is bounded, not
neglected (section 5). Then the two steps above are done for c_i and C_i instead of t_i and T_i.

## 5. Rounding errors

u = 2^-53 and gamma_k = k u / (1 - k u). The only property of the arithmetic that is used is the standard bound
|fl(AB) - AB| <= gamma_k |A||B| entrywise for inner products of length k, summed in any order, with or without fused
operations (Higham, Accuracy and Stability of Numerical Algorithms, section 3.5). The BLAS used by NumPy computes
products this way. Error bounds are evaluated in binary64 as well; `gam` carries two percent to spare for that, and other
bounds a factor 1.01, against relative errors below 1e-10. `TINY` covers underflow.

1. **Order** (`dominate`). To prove N >= X when X is only known as |X - Y| <= E entrywise: let S = fl(N - Y) and take any
   real matrix K (here from a Cholesky routine, whose accuracy does not matter). K K^T is positive semidefinite, so it is
   enough that F = N - X - K K^T is. With D = fl(S - K K^T), F differs from D entrywise by at most
   R = E + gamma_{m+2} |K||K|^T + gamma_2 (|S| + |D|). The program checks for weights w > 0 that
   (D_ii - R_ii) w_i > sum_{j != i} (|D_ij| + R_ij) w_j. So F is diagonally dominant after scaling with w, and positive
   semidefinite. N itself is a proposal: an upper bound of both Y plus a small diagonal.
2. **Crude sizes.** The recursion for T_i itself, with the entrywise error gamma |T||S||T|^T that also contains the
   rounding of T, gives S_i >= t_i t_i^T. Hence |t_i| <= sqrt(diag S_i). These numbers are far too large to prove
   d < 0, but r_i multiplies them by about 1e-13.
3. **Error of the chain C.** |r_i| <= rho_i := (|fl(L_i T_i - C_i L_{i+1})| + gamma (|L_i||T_i| + |C_i||L_{i+1}|)) |t_{i+1}|.
4. **Bounds Q_i.** (a + r)(a + r)^T <= (1 + e) a a^T + (1 + 1/e) r r^T with e = 2^-12, and
   r r^T <= diag(rho_j (rho . w) / w_j) by the Cauchy-Schwarz inequality. So Q_i has to dominate
   (1 + e) C_i(b) Q_{i+1} C_i(b)^T plus this diagonal, again with the entrywise rounding error of the products.
5. **Prefixes.** For a stored row vector p, |p c_i - fl(p C_i(b)) c_{i+1}| <= |p| v_i with
   v_i = rho_i + gamma |C_i(b)||c_{i+1}| and |c_{i+1}| <= |L_{i+1}||t_{i+1}|. Every prefix carries the sum r of these
   errors. It is closed only if p Q_i p^T plus its rounding error gamma (sum_j |p_j| sqrt(Q_jj))^2 is below (c - r)^2.

If any check fails, the program raises an error and prints no interval.

**Historical checks from #288286 at the earlier rate** (not part of the proof). For n = 12 the original author compared the transfer matrices with the definition of d on
all 4096 words; they agree to 2e-13. There the largest |d + c| is 4.1965e-5. With c replaced by 4.3e-5 the search
succeeds, and with 4.19e-5 it refuses, as it must. `run.py` repeats the comparison on six random words.

## 6. How the proposals are found

* **Potential.** The equation d(x) = -v is projected on matrix products in L^2 of a two-state Markov chain and solved one
  or two sites at a time by preconditioned GMRES, with a small implicit time step for stability. The weight is tilted
  towards sparse words, where the worst errors sit. This takes a few sweeps instead of hundreds of relaxation steps.
* **Bound.** Q_i is the smallest upper bound of two matrices in a metric. The metrics are the dual variables of the
  problem "minimise the bounds of the prefixes of length 12". They are updated by a forward sweep after each
  backward sweep, with more weight on prefixes that are hard to bound.
