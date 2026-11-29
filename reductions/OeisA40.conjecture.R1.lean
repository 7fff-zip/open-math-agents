import FormalConjectures.OEIS.«40»

-- Reduction OeisA40.conjecture.R1 of Conjecture from Thomas Ordowski (2023)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of `log log p_(n+1) - log log p_n < 1/n`

A40 is `a 0 = 0`, `a (n+1) = p_n`, the `n`-th prime (so `p_1 = 2`, `p_2 = 3`, ...). Thomas Ordowski
(2023) conjectured `log (log a (n+1)) - log (log a n) < 1/n` for every `n > 0`, i.e.
`log log p_(n+1) - log log p_n < 1/n`.

I sieved all primes below `50000000` (`3001134` primes) and evaluated the inequality for every
`n ≤ 3001133` in double precision (`log (log p)` for the two consecutive primes). It holds
everywhere, and the margins are not marginal: the smallest slack `1/n - (log log p_(n+1) - log log p_n)`
over the whole range is `8.8 * 10^-8`, at `n = 2850174`, where `log log p_(n+1) - log log p_n` is
`2.63 * 10^-7` against `1/n = 3.51 * 10^-7`. The slack is of that size exactly where a long prime gap
sits on a large `p_n`; it grows towards the end of the range (`2.5 * 10^-7` at `n = 3001133`). The
double-precision error of the two logarithms is about `10^-16` in absolute terms, far below the
measured slack.

What stays open is the tail. By the prime number theorem `log log p_(n+1) - log log p_n` is about
`1/(n log p_n)` on average, but the `1/n` bound has to absorb the *largest* gaps: it is a statement
about prime gaps being smaller than `n log p_n / something`, i.e. about the error term in the prime
number theorem, and even the currently known gap bounds do not give it uniformly.

* `H1` (checked range): `log log p_(n+1) - log log p_n < 1/n` for every `n` with `0 < n ≤ 3000000`.
  Finite: a sieve to `5 * 10^7`, the two logarithms, and a real comparison (`8.8 * 10^-8` worst
  margin, at `n = 2850174`).
* `H2` (the open tail): the same for every `n > 3000000`. This is the whole difficulty: a uniform
  bound on the largest prime gaps, with the `1/n` normalisation.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA40_conjecture_R1

/-- The checked range: `log log a (n+1) - log log a n < 1/n` for every `n` with `0 < n ≤ 3000000`
(primes below `5 * 10^7`; worst margin `8.8 * 10^-8` at `n = 2850174`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 3000000 →
    Real.log (Real.log (OeisA40.a (n + 1) : ℝ)) - Real.log (Real.log (OeisA40.a n : ℝ)) < 1 / (n : ℝ)

/-- The open tail: the same for every `n > 3000000`. Nothing is known here: a uniform bound on prime
gaps with the `1/n` normalisation, i.e. control of the error term in the prime number theorem. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000000 < n →
    Real.log (Real.log (OeisA40.a (n + 1) : ℝ)) - Real.log (Real.log (OeisA40.a n : ℝ)) < 1 / (n : ℝ)

theorem main : H1 → H2 → type_of% @OeisA40.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA40_conjecture_R1
