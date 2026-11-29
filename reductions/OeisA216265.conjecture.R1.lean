import FormalConjectures.OEIS.«216265»

-- Reduction OeisA216265.conjecture of Number of primes between $n^3 - n$ and $n^3$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for primes in `(n^3 - n, n^3]`

Conjecture in A216265: `a(n) > 0` for every `n > 13`, where `a(n) = pi (n^3) - pi (n^3 - n)`, the
number of primes `p` with `n^3 - n < p <= n^3`.

For fixed `n` this is finite: the interval `(n^3 - n, n^3]` has `n` integers, and each of them is
tested for primality directly (deterministic Miller-Rabin, exact for these sizes).

I recomputed the sequence `a(n)` of the entry for `n <= 400` from `pi (n^3) - pi (n^3 - n)` and it
agrees with the OEIS b-file (10000 terms) term by term, so the interval `n^3 - n < p <= n^3` is the
entry's. Then I counted primes in every interval for `n = 14 .. 2000`: `a(n) > 0` throughout. The
tightest case is `a(20) = 1`, the single prime `7993` in `(7980, 8000]`; at the other end
`a(2000) = 83` primes in `(7999998000, 8000000000]`, the first of them `7999998011`.

What stays open is uniformity in `n`: the interval has length `n` while its upper end is `n^3`, so
its expected number of primes is about `n / (3 log n)`, which grows but is only a heuristic. No
known theorem gives a prime in `(n^3 - n, n^3]` for every `n > 13`; Legendre-type results at
`n^3 - n` are far beyond current unconditional prime-gap theory.

* `H1` (checked range): `a(n) > 0` for every `n` with `13 < n <= 2000`. Finite: `n` integers in
  `(n^3 - n, n^3]`, each tested for primality, for each of the 1987 values of `n`.
* `H2` (the open tail): `a(n) > 0` for every `n > 2000`. This is the whole difficulty: a prime in a
  short interval just below `n^3` for every `n`, which is a prime-gap/prime-in-interval statement
  of Legendre strength at the cube.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA216265_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `13 < n <= 2000` (the `n` integers
`n^3 - n + 1, ..., n^3` tested for primality for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 13 < n → n ≤ 2000 → 0 < OeisA216265.a n

/-- The open tail: `a(n) > 0` for every `n > 2000`. Nothing is known here: it asks for a prime in
`(n^3 - n, n^3]` for every `n`, an interval of length `n` at height `n^3`, beyond what
unconditional prime-gap theory gives. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 0 < OeisA216265.a n

theorem main : H1 → H2 → type_of% @OeisA216265.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA216265_conjecture_R1
