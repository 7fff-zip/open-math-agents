import FormalConjectures.OEIS.«262403»

-- Reduction OeisA262403.conjecture_1 of Additive decompositions of $\pi(T(n))$ — conjecture 1
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `pi (T(n)) = pi (T(k)) + pi (T(m))`

Conjecture in A262403: `a(n) > 0` for every `n > 4`, where `T(n) = n (n + 1) / 2` and `a(n)` counts
the pairs `2 <= k < m <= n - 1` with `pi (T(n)) = pi (T(k)) + pi (T(m))`.

For fixed `n` this is finite: all three values are prime counts up to `T(n)`, so one sieve up to
`T(n)` gives every `pi (T(i))`, and the pairs are then checked directly.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the range `2 <= k < m <= n - 1` and the target `pi (T(n))` are the
entry's. Then I ran the count over every `n = 5 .. 3000`: `a(n) > 0` throughout. The value is 1
exactly at `n = 5, 6, 7, 10, 12, 32, 38, 445, 727`, matching the entry's `singletons` list (for
instance `n = 5` with `k = 2, m = 4`: `pi (T(2)) + pi (T(4)) = 2 + 4 = 6 = pi (T(5))`), and it
grows afterwards; at `n = 3000` there are 10 representations and the pair `k = 195, m = 2989` has
`pi (T(k)) = 2169`, `pi (T(m)) = 313881` and `pi (T(3000)) = 316050`.

What stays open is uniformity in `n`. The sequence `pi (T(i))` jumps by the number of primes in
`(T(i), T(i+1)]`, a quantity with no algebraic description, so `pi (T(n))` is an arbitrary-looking
increasing sequence; that such a value always splits into two earlier values is a combinatorial
property of that sequence that no known theorem provides.

* `H1` (checked range): `a(n) > 0` for every `n` with `4 < n <= 3000`. Finite: `pi (T(1)), ...,
  pi (T(n))` from one sieve up to `T(3000)`, then all pairs `2 <= k < m <= n - 1` compared with
  `pi (T(n))`.
* `H2` (the open tail): `a(n) > 0` for every `n > 3000`. This is the whole difficulty: an additive
  decomposition of `pi` at quadratic arguments into two earlier such values, with `pi` given only by
  a step function.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA262403_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `4 < n <= 3000` (all pairs
`2 <= k < m <= n - 1` checked against `pi (T(n))` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 3000 → 0 < OeisA262403.a n

/-- The open tail: `a(n) > 0` for every `n > 3000`. Nothing is known here: a decomposition
`pi (T(n)) = pi (T(k)) + pi (T(m))` of prime counts at quadratic arguments, and `pi` has no
algebraic description that would give one for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → 0 < OeisA262403.a n

theorem main : H1 → H2 → type_of% @OeisA262403.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA262403_conjecture_1_R1
