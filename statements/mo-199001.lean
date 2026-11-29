import Mathlib

/-!
# Experimentation with partial Euler products

Source: https://mathoverflow.net/questions/199001/experimentation-with-partial-euler-products
Credit: @xor2k

The question (MathOverflow 199001) considers the Dirichlet series
  zeta(s) prod_{Omega(n)=2} (1/(1 - n^{-s}))^{-1} = zeta(s) prod_{Omega(n)=2} (1 - n^{-s}),
the product running over the semiprimes n, and reads:
  Taking only the primorial denominators from #3 upwards and ignoring the s exponent:
  -2/30 - 2/210 + 6/2310 + 16/30030 - 20/510510 - 132/9699690 + 28/223092870 + ...
  which are clearly the coefficients of the Taylor expansion of exp(x - x^2/2)
  CoefficientList[Series[Exp[x - x^2/2], {x, 0, 10}], x] Range[0, 10]!
  [...]
  Why do the sieved values of the primorial terms add up to precisely the coefficients of the
  Taylor expansion?

What is stated: the observation behind the question, namely that for every k >= 3 the
coefficient of (p_1 p_2 ... p_k)^{-s} in zeta(s) prod_{Omega(n)=2} (1 - n^{-s}) equals the k-th
entry of the Mathematica list above, i.e. k! times the k-th Taylor coefficient of
exp(x - x^2/2) at x = 0, which is the k-th derivative of exp(x - x^2/2) at 0. The request for a
combinatorial explanation is not a formal statement; the remark that the result agrees with an
identity of Mathar and the approximate product formula are not stated.

Conventions and reading choices:
* Omega(n) is the number of prime factors of n counted with multiplicity,
  `n.primeFactorsList.length`; the semiprimes are the n with Omega(n) = 2 (this includes the
  squares p^2, as the sieving step (1 - 4^{-s}) zeta(s) of the question shows).
* Expanding the Euler product, prod_{Omega(n)=2} (1 - n^{-s}) is the sum over all finite sets S
  of distinct semiprimes of (-1)^{|S|} (prod S)^{-s}; multiplying by zeta(s) = sum_m m^{-s}, the
  coefficient of m^{-s} is the sum of (-1)^{|S|} over the finite sets S of semiprimes whose product
  divides m. Every element of such an S divides m, so S runs over the subsets of the semiprime
  divisors of m; this is `coeff m`. (Check: `coeff` is -1 at 12, 18, 20, 28, 36, 44 and -2 at 30
  and 42, the first terms listed in the question.)
* The k-th primorial p_k# = p_1 p_2 ... p_k is the product of the first k primes,
  `Nat.nth Nat.Prime 0 = 2`, `Nat.nth Nat.Prime 1 = 3`, ...; so k = 3 gives 30 (the first
  denominator of the list) and the listed values are k = 3, ..., 9.
* The k-th entry of CoefficientList[Series[Exp[x - x^2/2], ...]] Range[0, 10]! is k! times the
  k-th Taylor coefficient, i.e. `iteratedDeriv k (fun x => Real.exp (x - x ^ 2 / 2)) 0`.
* The question says from #3 upwards, so `main` is stated for k >= 3.
-/

namespace OMA.S_mo_199001

/-- The semiprime divisors of `m`: the divisors `d` with exactly two prime factors counted with
multiplicity. -/
def semiprimeDivisors (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun d => d.primeFactorsList.length = 2

/-- The coefficient of `m^{-s}` in `zeta(s) * prod_{Omega(n)=2} (1 - n^{-s})`: the sum of
`(-1)^{|S|}` over the sets `S` of semiprimes whose product divides `m`. -/
def coeff (m : ℕ) : ℤ :=
  ∑ S ∈ (semiprimeDivisors m).powerset with (∏ d ∈ S, d) ∣ m, (-1 : ℤ) ^ S.card

/-- The product of the first `k` primes. -/
noncomputable def primorialK (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- For every `k ≥ 3`, the coefficient at the `k`-th primorial equals `k!` times the `k`-th
Taylor coefficient of `exp(x - x^2/2)` at `0`. -/
theorem main :
    ∀ k : ℕ, 3 ≤ k →
      (coeff (primorialK k) : ℝ) = iteratedDeriv k (fun x : ℝ => Real.exp (x - x ^ 2 / 2)) 0 := by
  sorry

end OMA.S_mo_199001
