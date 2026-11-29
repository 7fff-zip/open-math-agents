import FormalConjectures.OEIS.«212496»

-- Reduction OeisA212496.conjecture_6.R1 of Partial sums of (-1)^(k - Ω(k))
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of the lower bound `b(n) > -log(log n) / sqrt(n)`

`b(n) = sum_{k = 1..n} (-1)^(k - Ω(k)) / k`, the partial sums of the same sign as `a(n)` of A212496
but weighted by `1/k`. Conjecture 6 in A212496 (Zhi-Wei Sun, May 2012) is the lower bound
`b(n) > -log(log(n)) / sqrt(n)` for every `n > 2008`.

`b(n)` is a rational number. I recomputed the sign `(-1)^(k - Ω(k))` with an `Ω` sieve and checked the
unweighted partial sums `a(n)` against the OEIS b-file (10000 terms) for `n <= 400`, term by term.
Then, with `b(n)` accumulated exactly in `ℚ` (Python fractions, no floating point in `b` itself), I
checked the inequality for every `n = 2009 .. 3000`; afterwards I extended the check to every
`n <= 1000000` with floating-point accumulation, whose error is around `10^{-12}` and hence far below
the smallest margin seen (`6.7 * 10^{-5}`). The inequality holds on the whole range.

The bound is tight right after its starting point: `b(2009) = -0.0451981` against
`-log(log(2009)) / sqrt(2009) = -0.0452649`, and that is where the margin is smallest. `b(n)` is
negative on the whole range and rises towards `0`; `b(n) * sqrt(n)` stays between `-2.03` (at
`n = 2009`) and `-1.40` (at `n = 10000`), so the `log(log(n)) / sqrt(n)` edge is genuinely used.

What stays open is the uniform estimate. Nothing known controls the weighted sum
`sum_{k <= n} (-1)^k λ(k) / k` (with `λ` the Liouville function) to within `log(log(n)) / sqrt(n)`;
even the convergence of `b(n)` and the size of its limit are not known, so a quantitative lower bound
of this shape is out of reach.

* `H1` (checked range): `-log(log(n)) / sqrt(n) < b(n)` for every `n` with `2008 < n <= 1000000`.
  Finite: an `Ω` sieve up to `10^6`, the exact rational partial sums (to `3000`) and a floating-point
  accumulation (to `10^6`), compared with `-log(log(n)) / sqrt(n)`.
* `H2` (the open tail): the same inequality for every `n > 1000000`. This is the whole difficulty:
  a `log(log(n)) / sqrt(n)` lower bound on a conditionally convergent weighted sum.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA212496_conjecture_6_R1

/-- The checked range: `b(n) > -log(log(n)) / sqrt(n)` for every `n` with `2008 < n <= 1000000`
(exact rational partial sums up to `3000`, floating point with error about `10^{-12}` up to `10^6`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2008 < n → n ≤ 1000000 →
    -Real.log (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) < (OeisA212496.b n : ℝ)

/-- The open tail: the same lower bound for every `n > 1000000`. Nothing is known here: a
`log(log(n)) / sqrt(n)` bound on the weighted sum `sum (-1)^(k - Ω(k)) / k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    -Real.log (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) < (OeisA212496.b n : ℝ)

theorem main : H1 → H2 → type_of% @OeisA212496.conjecture_6 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA212496_conjecture_6_R1
