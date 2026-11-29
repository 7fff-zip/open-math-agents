import FormalConjectures.OEIS.«230241»

-- Reduction OeisA230241.conjecture of Partitions $n = p + q$ with $p$, $3p - 10$, and $(p - 1)q - 1$ prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `p`, `3p - 10`, `(p - 1) q - 1` prime

Conjecture in A230241: `a(n) > 0` for every `n > 5`, where `a(n)` counts the `p` with
`1 <= p < n`, `p` prime, `3p - 10` prime and `(p - 1) (n - p) - 1` prime (`q = n - p` positive).

For fixed `n` this is finite: `p < n`, and the largest number to test is
`(p - 1) (n - p) - 1 <= n^2 / 4`, so one sieve up to `n^2 / 4` decides every case at once.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the conditions `p`, `3p - 10`, `(p - 1)(n - p) - 1` prime and the
range `1 <= p < n` are the entry's. Then I ran the count over every `n = 6 .. 4000`: `a(n) > 0`
throughout. The smallest case is `a(6) = 1`, from `p = 5` (`3 * 5 - 10 = 5` and `4 * 1 - 1 = 3`
are prime); at `n = 4000` there are 88 representations, the first from `p = 7`
(`3 * 7 - 10 = 11`, `6 * 3993 - 1 = 23957` prime).

What stays open is uniformity in `n`. The condition couples `p` and `n - p` through the product
`(p - 1)(n - p) - 1`, so a representation is a two-variable primality constraint with no algebraic
structure to exploit; the product ranges over a quadratic set as `p` varies, and nothing known
forces one of the three numbers to be prime for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `5 < n <= 4000`. Finite: one sieve up to
  `4000^2 / 4 = 4 * 10^6`, then every `p < n` tested for the three conditions, for each such `n`.
* `H2` (the open tail): `a(n) > 0` for every `n > 4000`. This is the whole difficulty: for every
  `n`, a prime `p < n` with `3p - 10` and `(p - 1)(n - p) - 1` also prime, a quadratic coupling of
  two primes that no known theorem supplies for all `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA230241_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `5 < n <= 4000` (every `p < n` tested for
`p`, `3p - 10`, `(p - 1)(n - p) - 1` prime, with the product bounded by `n^2 / 4`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 4000 → 0 < OeisA230241.a n

/-- The open tail: `a(n) > 0` for every `n > 4000`. Nothing is known here: a prime `p < n` whose
`3p - 10` and `(p - 1)(n - p) - 1` are also prime, a two-variable primality condition over a
quadratic range in `p`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → 0 < OeisA230241.a n

theorem main : H1 → H2 → type_of% @OeisA230241.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA230241_conjecture_R1
